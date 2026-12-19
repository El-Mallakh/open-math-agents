-- fac_part_03.lean (t387): gap-table entries 1200..1599 (400 entries).
-- hprime_1200.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_1200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1433, 1), (15271, 1), (87277, 1), (10526851, 1), (2431384359573677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1433
  · exact FacP1.primeP15271
  · exact FacP3.primeP87277
  · exact FacP8.primeP10526851
  · exact FacP19.primeP2431384359573677

private theorem hprime_1201 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (271, 1), (297403, 1), (129826025215785068929333963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP271
  · exact FacP4.primeP297403
  · exact FacP26.primeP129826025215785068929333963

private theorem hprime_1202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 2), (857, 1), (2161, 1), (146057, 1), (3872882934519560141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP857
  · exact FacP0.primeP2161
  · exact FacP3.primeP146057
  · exact FacP21.primeP3872882934519560141

private theorem hprime_1203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (23, 1), (2277217012605465628901634280863857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP2277217012605465628901634280863857

private theorem hprime_1204 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (1217053, 1), (15723313, 1), (1113551071, 1), (16038358711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP6.primeP1217053
  · exact FacP8.primeP15723313
  · exact FacP11.primeP1113551071
  · exact FacP13.primeP16038358711

private theorem hprime_1205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (67, 1), (24799, 1), (14810197, 1), (128563036624551554563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP67
  · exact FacP1.primeP24799
  · exact FacP8.primeP14810197
  · exact FacP23.primeP128563036624551554563

private theorem hprime_1206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (347, 1), (6737, 1), (1668803, 1), (168663342585782617190459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP347
  · exact FacP0.primeP6737
  · exact FacP6.primeP1668803
  · exact FacP25.primeP168663342585782617190459

private theorem hprime_1207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10223564275254939952574319578629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP29.primeP10223564275254939952574319578629

private theorem hprime_1208 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (54933322989067, 1), (17301947155789206133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP17.primeP54933322989067
  · exact FacP22.primeP17301947155789206133

private theorem hprime_1209 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (2356927488348006078251299112419879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP2356927488348006078251299112419879

private theorem hprime_1210 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (76597519, 1), (1584121846831, 1), (83405077374889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP9.primeP76597519
  · exact FacP15.primeP1584121846831
  · exact FacP17.primeP83405077374889

private theorem hprime_1211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (9857, 1), (9734318651, 1), (6093385597174118648497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP9857
  · exact FacP13.primeP9734318651
  · exact FacP24.primeP6093385597174118648497

private theorem hprime_1212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (71, 1), (174800520663531002692574808277279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP71
  · exact FacP29.primeP174800520663531002692574808277279

private theorem hprime_1213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (152207327089533295083235439135584657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP30.primeP152207327089533295083235439135584657

private theorem hprime_1214 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (8081, 1), (14469608890400858539687081282841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP8081
  · exact FacP29.primeP14469608890400858539687081282841

private theorem hprime_1215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1583, 1), (11121953, 1), (37346851056908003790575663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1583
  · exact FacP8.primeP11121953
  · exact FacP26.primeP37346851056908003790575663

private theorem hprime_1216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5413, 1), (2785799533997357, 1), (76728277707738611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5413
  · exact FacP19.primeP2785799533997357
  · exact FacP20.primeP76728277707738611

private theorem hprime_1217 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31981, 1), (38693, 1), (21831907813, 1), (264727923088102121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP31981
  · exact FacP2.primeP38693
  · exact FacP13.primeP21831907813
  · exact FacP21.primeP264727923088102121

private theorem hprime_1218 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 3), (6427, 1), (38675299345976907891598679857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6427
  · exact FacP28.primeP38675299345976907891598679857

private theorem hprime_1219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (30921853, 1), (15073231523113, 1), (107312450576063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP30921853
  · exact FacP17.primeP15073231523113
  · exact FacP18.primeP107312450576063

private theorem hprime_1220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (467, 1), (2287, 1), (84208049948018102503848991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP467
  · exact FacP0.primeP2287
  · exact FacP26.primeP84208049948018102503848991

private theorem hprime_1221 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (114713, 1), (4037933, 1), (49237529101, 1), (147329127093691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP114713
  · exact FacP7.primeP4037933
  · exact FacP14.primeP49237529101
  · exact FacP18.primeP147329127093691

private theorem hprime_1222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (1093, 1), (33053, 1), (227407, 1), (16294093, 1), (506839504044241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP1093
  · exact FacP2.primeP33053
  · exact FacP4.primeP227407
  · exact FacP8.primeP16294093
  · exact FacP18.primeP506839504044241

private theorem hprime_1223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8017, 1), (328061, 1), (249903511877656802954623859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP8017
  · exact FacP4.primeP328061
  · exact FacP26.primeP249903511877656802954623859

private theorem hprime_1224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (2322137854228911015860649893069069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP30.primeP2322137854228911015860649893069069

private theorem hprime_1225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (41, 1), (21939817, 1), (256012302841, 1), (1826100584881919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP8.primeP21939817
  · exact FacP15.primeP256012302841
  · exact FacP19.primeP1826100584881919

private theorem hprime_1226 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (12919, 1), (10172488739701643623604259366631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12919
  · exact FacP29.primeP10172488739701643623604259366631

private theorem hprime_1227 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (19, 1), (211, 1), (52249, 1), (36781094971, 1), (216970843999111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP211
  · exact FacP2.primeP52249
  · exact FacP13.primeP36781094971
  · exact FacP18.primeP216970843999111

private theorem hprime_1228 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (6011, 1), (7559, 1), (47591, 1), (23902783, 1), (4115346903530147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP6011
  · exact FacP0.primeP7559
  · exact FacP2.primeP47591
  · exact FacP8.primeP23902783
  · exact FacP19.primeP4115346903530147

private theorem hprime_1229 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (17519, 1), (595461787, 1), (503816480955936659023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP17519
  · exact FacP11.primeP595461787
  · exact FacP23.primeP503816480955936659023

private theorem hprime_1230 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (435221, 1), (714073787458206224245607500643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP435221
  · exact FacP28.primeP714073787458206224245607500643

private theorem hprime_1231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (137, 1), (3342509, 1), (7723927, 1), (8712860412617350949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP0.primeP137
  · exact FacP7.primeP3342509
  · exact FacP7.primeP7723927
  · exact FacP22.primeP8712860412617350949

private theorem hprime_1232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1696838650489, 1), (387072477510118164486053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP1696838650489
  · exact FacP25.primeP387072477510118164486053

private theorem hprime_1233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (656750818411300580221688567649911809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP656750818411300580221688567649911809

private theorem hprime_1234 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (560489, 1), (234340534106751203428666063823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP560489
  · exact FacP28.primeP234340534106751203428666063823

private theorem hprime_1235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (571, 1), (3326119, 1), (30624107, 1), (10050863071101770221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP571
  · exact FacP7.primeP3326119
  · exact FacP9.primeP30624107
  · exact FacP22.primeP10050863071101770221

private theorem hprime_1236 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (950026305360413755589255097914569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP950026305360413755589255097914569

private theorem hprime_1237 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (315995814553, 1), (1739556367474913031738091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP15.primeP315995814553
  · exact FacP25.primeP1739556367474913031738091

private theorem hprime_1238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1011457982393, 1), (1944686253190195258501097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP1011457982393
  · exact FacP25.primeP1944686253190195258501097

private theorem hprime_1239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1709, 1), (280743321458468124717922640847749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1709
  · exact FacP29.primeP280743321458468124717922640847749

private theorem hprime_1240 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (311, 1), (6183714727, 1), (119756530121, 1), (570196988609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP12.primeP6183714727
  · exact FacP14.primeP119756530121
  · exact FacP15.primeP570196988609

private theorem hprime_1241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (6780346553, 1), (17273780050964251506578611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP12.primeP6780346553
  · exact FacP26.primeP17273780050964251506578611

private theorem hprime_1242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (59, 1), (1465081, 1), (105566897, 1), (764546505290252323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP6.primeP1465081
  · exact FacP9.primeP105566897
  · exact FacP21.primeP764546505290252323

private theorem hprime_1243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1181, 1), (14423, 1), (1215410103073259543073863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1181
  · exact FacP1.primeP14423
  · exact FacP25.primeP1215410103073259543073863

private theorem hprime_1244 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10837, 1), (790229899, 1), (16857186839, 1), (142479207961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10837
  · exact FacP11.primeP790229899
  · exact FacP13.primeP16857186839
  · exact FacP14.primeP142479207961

private theorem hprime_1245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (2381, 1), (176458744827857325648793790354209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP2381
  · exact FacP29.primeP176458744827857325648793790354209

private theorem hprime_1246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (11071, 1), (93845124947248308253452237001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP1.primeP11071
  · exact FacP28.primeP93845124947248308253452237001

private theorem hprime_1247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (37, 1), (47, 1), (327179, 1), (42670007, 1), (8134948730218328321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP4.primeP327179
  · exact FacP9.primeP42670007
  · exact FacP22.primeP8134948730218328321

private theorem hprime_1248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (461, 1), (811306271933917849335439229299231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP461
  · exact FacP30.primeP811306271933917849335439229299231

private theorem hprime_1249 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (1127909136644771423634335021697313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP1127909136644771423634335021697313

private theorem hprime_1250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2001509, 1), (9735143306143, 1), (366545660592310057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2001509
  · exact FacP16.primeP9735143306143
  · exact FacP21.primeP366545660592310057

private theorem hprime_1251 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (219154499, 1), (533440685663403421324361593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP219154499
  · exact FacP27.primeP533440685663403421324361593

private theorem hprime_1252 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (28510789, 1), (23014666333892268536461300477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP28510789
  · exact FacP27.primeP23014666333892268536461300477

private theorem hprime_1253 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (4075429, 1), (7955439599, 1), (33731969751218201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP7.primeP4075429
  · exact FacP12.primeP7955439599
  · exact FacP20.primeP33731969751218201

private theorem hprime_1254 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (46893165419527186812200209259151511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP46893165419527186812200209259151511

private theorem hprime_1255 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (131199171799003002364066850021259763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP131199171799003002364066850021259763

private theorem hprime_1256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (739, 1), (51428238791, 1), (17259283816552006132823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP739
  · exact FacP14.primeP51428238791
  · exact FacP24.primeP17259283816552006132823

private theorem hprime_1257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (3929, 1), (26838585277117, 1), (62359555938925823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP3929
  · exact FacP17.primeP26838585277117
  · exact FacP20.primeP62359555938925823

private theorem hprime_1258 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (655801101238819711437680633733166543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP655801101238819711437680633733166543

private theorem hprime_1259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (643, 1), (2932839612472033491564958075338577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP643
  · exact FacP30.primeP2932839612472033491564958075338577

private theorem hprime_1260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (21467, 1), (46855759287361, 1), (5968877772654773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP1.primeP21467
  · exact FacP17.primeP46855759287361
  · exact FacP19.primeP5968877772654773

private theorem hprime_1261 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (6599699, 1), (1168735497360372381549859987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP7.primeP6599699
  · exact FacP27.primeP1168735497360372381549859987

private theorem hprime_1262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (51109, 1), (175419506369, 1), (286567386647083081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP2.primeP51109
  · exact FacP14.primeP175419506369
  · exact FacP21.primeP286567386647083081

private theorem hprime_1263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (66933942659, 1), (106634867916919497901490089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP66933942659
  · exact FacP26.primeP106634867916919497901490089

private theorem hprime_1264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (359, 1), (1826066001964532634121096161742117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP359
  · exact FacP30.primeP1826066001964532634121096161742117

private theorem hprime_1265 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (235265507, 1), (135931833421, 1), (29693468606621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP10.primeP235265507
  · exact FacP14.primeP135931833421
  · exact FacP17.primeP29693468606621

private theorem hprime_1266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (947, 1), (1439, 1), (20679587, 1), (289882771026392855609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP947
  · exact FacP0.primeP1439
  · exact FacP8.primeP20679587
  · exact FacP23.primeP289882771026392855609

private theorem hprime_1267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2441, 1), (2923686472547103765479503760308463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2441
  · exact FacP30.primeP2923686472547103765479503760308463

private theorem hprime_1268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (1270279, 1), (120701173452831196585665309391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP6.primeP1270279
  · exact FacP28.primeP120701173452831196585665309391

private theorem hprime_1269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (67, 1), (38561, 1), (131611, 1), (148243243434890232644909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP2.primeP38561
  · exact FacP3.primeP131611
  · exact FacP25.primeP148243243434890232644909

private theorem hprime_1270 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (131053133300430388849823904193767679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP131053133300430388849823904193767679

private theorem hprime_1271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (887, 1), (136033556877309167117348573406559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP887
  · exact FacP29.primeP136033556877309167117348573406559

private theorem hprime_1272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (214733, 1), (5248286761619438244761482201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP4.primeP214733
  · exact FacP27.primeP5248286761619438244761482201

private theorem hprime_1273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (10406975212511, 1), (127149293116156966397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP16.primeP10406975212511
  · exact FacP23.primeP127149293116156966397

private theorem hprime_1274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 2), (570217, 1), (2938787876901900665866762081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP5.primeP570217
  · exact FacP27.primeP2938787876901900665866762081

private theorem hprime_1275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (113, 1), (773, 1), (69377651207752843871097257323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP113
  · exact FacP0.primeP773
  · exact FacP28.primeP69377651207752843871097257323

private theorem hprime_1276 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (745933, 1), (46261651, 1), (16717045019, 1), (1135512173377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP745933
  · exact FacP9.primeP46261651
  · exact FacP13.primeP16717045019
  · exact FacP15.primeP1135512173377

private theorem hprime_1277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (199, 1), (946131038420641, 1), (14083887395049779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP18.primeP946131038420641
  · exact FacP19.primeP14083887395049779

private theorem hprime_1278 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (79, 1), (4292907097, 1), (7287037668184696275383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP79
  · exact FacP12.primeP4292907097
  · exact FacP24.primeP7287037668184696275383

private theorem hprime_1279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (12996251, 1), (2171357203, 1), (2519589180061318759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP12996251
  · exact FacP12.primeP2171357203
  · exact FacP21.primeP2519589180061318759

private theorem hprime_1280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (20686629672607, 1), (318687362392207123052999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP20686629672607
  · exact FacP25.primeP318687362392207123052999

private theorem hprime_1281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (743, 1), (11621, 1), (84211, 1), (2640269462805804774313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP743
  · exact FacP1.primeP11621
  · exact FacP3.primeP84211
  · exact FacP23.primeP2640269462805804774313

private theorem hprime_1282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (531837421, 1), (3694575770326668708092675201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP531837421
  · exact FacP27.primeP3694575770326668708092675201

private theorem hprime_1283 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (109903, 1), (2576149369, 1), (3352969293533393057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP3.primeP109903
  · exact FacP12.primeP2576149369
  · exact FacP21.primeP3352969293533393057

private theorem hprime_1284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (45751, 1), (13363963, 1), (3349909501, 1), (8639244225373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP2.primeP45751
  · exact FacP8.primeP13363963
  · exact FacP12.primeP3349909501
  · exact FacP16.primeP8639244225373

private theorem hprime_1285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (48788888712717347357098895172866089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP48788888712717347357098895172866089

private theorem hprime_1286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (40403164106092007674050840431237983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP30.primeP40403164106092007674050840431237983

private theorem hprime_1287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4538384047, 1), (169491565273, 1), (9268843390919941, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP4538384047
  · exact FacP14.primeP169491565273
  · exact FacP19.primeP9268843390919941

private theorem hprime_1288 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (691, 1), (10267, 1), (5145403, 1), (3585434264128255351991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP691
  · exact FacP1.primeP10267
  · exact FacP7.primeP5145403
  · exact FacP24.primeP3585434264128255351991

private theorem hprime_1289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (2543, 1), (556069, 1), (25794285457, 1), (1069130547625193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2543
  · exact FacP5.primeP556069
  · exact FacP13.primeP25794285457
  · exact FacP18.primeP1069130547625193

private theorem hprime_1290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (978151659239, 1), (51458226068278257510629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP15.primeP978151659239
  · exact FacP24.primeP51458226068278257510629

private theorem hprime_1291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (2789, 1), (68065421383719075915336421237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP2789
  · exact FacP28.primeP68065421383719075915336421237

private theorem hprime_1292 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (17, 1), (577, 1), (3491, 1), (38449, 1), (2673691123, 1), (27213567014483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP577
  · exact FacP0.primeP3491
  · exact FacP2.primeP38449
  · exact FacP12.primeP2673691123
  · exact FacP17.primeP27213567014483

private theorem hprime_1293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (199, 1), (30113, 1), (136309001, 1), (24669330476473062199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP199
  · exact FacP2.primeP30113
  · exact FacP10.primeP136309001
  · exact FacP22.primeP24669330476473062199

private theorem hprime_1294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (238837637, 1), (29842199816719794520275132491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP238837637
  · exact FacP28.primeP29842199816719794520275132491

private theorem hprime_1295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (67, 1), (431, 1), (3389, 1), (8695051, 1), (8330450490654377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP431
  · exact FacP0.primeP3389
  · exact FacP8.primeP8695051
  · exact FacP19.primeP8330450490654377

private theorem hprime_1296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (28439052359858997116933132928748381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP28439052359858997116933132928748381

private theorem hprime_1297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (181195982566826399670000880793408879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP181195982566826399670000880793408879

private theorem hprime_1298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (11083938045586906623927164580472261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP30.primeP11083938045586906623927164580472261

private theorem hprime_1299 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (521, 1), (3181, 1), (2148266881, 1), (15634005863731983731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP521
  · exact FacP0.primeP3181
  · exact FacP12.primeP2148266881
  · exact FacP22.primeP15634005863731983731

private theorem hprime_1300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (250961068942289, 1), (194345154197796839639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP250961068942289
  · exact FacP23.primeP194345154197796839639

private theorem hprime_1301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (20040689, 1), (32627591845535675636019276733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP20040689
  · exact FacP28.primeP32627591845535675636019276733

private theorem hprime_1302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (208673, 1), (5536313477232899112035216475229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP208673
  · exact FacP29.primeP5536313477232899112035216475229

private theorem hprime_1303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (337, 1), (21141648321878040218082561998998817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP337
  · exact FacP30.primeP21141648321878040218082561998998817

private theorem hprime_1304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12343, 1), (2645101, 1), (911920549, 1), (21960660052476247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12343
  · exact FacP6.primeP2645101
  · exact FacP11.primeP911920549
  · exact FacP20.primeP21960660052476247

private theorem hprime_1305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (359, 1), (961313, 1), (19024075890669942577049063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP359
  · exact FacP5.primeP961313
  · exact FacP26.primeP19024075890669942577049063

private theorem hprime_1306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (317, 1), (206163758712479389433060656727659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP0.primeP317
  · exact FacP29.primeP206163758712479389433060656727659

private theorem hprime_1307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (153289598178809013033108127007665807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP153289598178809013033108127007665807

private theorem hprime_1308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (53, 1), (809, 1), (8628077, 1), (60923333942644058186263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP809
  · exact FacP8.primeP8628077
  · exact FacP24.primeP60923333942644058186263

private theorem hprime_1309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (2671, 1), (179229956917819020960890636578343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2671
  · exact FacP29.primeP179229956917819020960890636578343

private theorem hprime_1310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (6323434785447267639322783004038973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP6323434785447267639322783004038973

private theorem hprime_1311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (1021, 1), (67914528691, 1), (55757023743428815723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP1021
  · exact FacP14.primeP67914528691
  · exact FacP22.primeP55757023743428815723

private theorem hprime_1312 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (467, 1), (4676767, 1), (232111277719, 1), (1042291266091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP467
  · exact FacP7.primeP4676767
  · exact FacP14.primeP232111277719
  · exact FacP15.primeP1042291266091

private theorem hprime_1313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (61283, 1), (12860132751769, 1), (291385688426841487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP2.primeP61283
  · exact FacP16.primeP12860132751769
  · exact FacP21.primeP291385688426841487

private theorem hprime_1314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (33165638394078460106933285709547061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP30.primeP33165638394078460106933285709547061

private theorem hprime_1315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1697, 1), (115021, 1), (24115103, 1), (79398801760700340887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1697
  · exact FacP3.primeP115021
  · exact FacP8.primeP24115103
  · exact FacP22.primeP79398801760700340887

private theorem hprime_1316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (3671, 1), (306517, 1), (184092547, 1), (1808489250559895767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP3671
  · exact FacP4.primeP306517
  · exact FacP10.primeP184092547
  · exact FacP21.primeP1808489250559895767

private theorem hprime_1317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3349462904286207700200613536237649259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3349462904286207700200613536237649259

private theorem hprime_1318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (199, 1), (653, 1), (6420833, 1), (46018451141489176715297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP0.primeP653
  · exact FacP7.primeP6420833
  · exact FacP24.primeP46018451141489176715297

private theorem hprime_1319 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (89, 1), (1721, 1), (25783183, 1), (953176039, 1), (6935884605149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP1721
  · exact FacP8.primeP25783183
  · exact FacP11.primeP953176039
  · exact FacP16.primeP6935884605149

private theorem hprime_1320 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (881779, 1), (5225971816733, 1), (425909245232039873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP881779
  · exact FacP16.primeP5225971816733
  · exact FacP21.primeP425909245232039873

private theorem hprime_1321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (1967952629, 1), (31997069776655073544865069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP12.primeP1967952629
  · exact FacP26.primeP31997069776655073544865069

private theorem hprime_1322 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (12589, 1), (578635568417, 1), (290810880283371599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP12589
  · exact FacP15.primeP578635568417
  · exact FacP21.primeP290810880283371599

private theorem hprime_1323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (402443, 1), (407985925117, 1), (108201658175825243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP5.primeP402443
  · exact FacP15.primeP407985925117
  · exact FacP20.primeP108201658175825243

private theorem hprime_1324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1843594607, 1), (1064469009499994172076433083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP1843594607
  · exact FacP27.primeP1064469009499994172076433083

private theorem hprime_1325 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (26053, 1), (304634180589556356304943029711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP26053
  · exact FacP28.primeP304634180589556356304943029711

private theorem hprime_1326 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (997, 1), (39409, 1), (185022989391511, 1), (978518805217381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP997
  · exact FacP2.primeP39409
  · exact FacP18.primeP185022989391511
  · exact FacP18.primeP978518805217381

private theorem hprime_1327 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (857671, 1), (99173953517, 1), (7668833285576231261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP857671
  · exact FacP14.primeP99173953517
  · exact FacP22.primeP7668833285576231261

private theorem hprime_1328 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (130445514912239305035899944328337329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP130445514912239305035899944328337329

private theorem hprime_1329 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (53, 1), (594037, 1), (347603611, 1), (2794495764482478103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP594037
  · exact FacP10.primeP347603611
  · exact FacP21.primeP2794495764482478103

private theorem hprime_1330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (309233752004856212480641800037093367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP309233752004856212480641800037093367

private theorem hprime_1331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (4027, 1), (5144656393, 1), (335986114006999466221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4027
  · exact FacP12.primeP5144656393
  · exact FacP23.primeP335986114006999466221

private theorem hprime_1332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (227, 1), (677, 1), (1719248779, 1), (12458218417, 1), (198096500471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP0.primeP677
  · exact FacP11.primeP1719248779
  · exact FacP13.primeP12458218417
  · exact FacP14.primeP198096500471

private theorem hprime_1333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (4071034619, 1), (7922419669, 1), (546373083607997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP12.primeP4071034619
  · exact FacP12.primeP7922419669
  · exact FacP18.primeP546373083607997

private theorem hprime_1334 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (41, 1), (40559, 1), (146041321, 1), (3904877891911869199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP2.primeP40559
  · exact FacP10.primeP146041321
  · exact FacP21.primeP3904877891911869199

private theorem hprime_1335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (659, 1), (37117, 1), (375017, 1), (1996793, 1), (44545098732679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP659
  · exact FacP2.primeP37117
  · exact FacP4.primeP375017
  · exact FacP6.primeP1996793
  · exact FacP17.primeP44545098732679

private theorem hprime_1336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3177395784597336428721426042262082951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3177395784597336428721426042262082951

private theorem hprime_1337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13901, 1), (87683, 1), (5833266667204679518981107139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13901
  · exact FacP3.primeP87683
  · exact FacP27.primeP5833266667204679518981107139

private theorem hprime_1338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (193, 1), (784546591, 1), (1931496949, 1), (6707984770636733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP193
  · exact FacP11.primeP784546591
  · exact FacP12.primeP1931496949
  · exact FacP19.primeP6707984770636733

private theorem hprime_1339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (204509, 1), (2272988017, 1), (899686500740694222503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP4.primeP204509
  · exact FacP12.primeP2272988017
  · exact FacP23.primeP899686500740694222503

private theorem hprime_1340 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (149, 1), (20233, 1), (98605415761830028136093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP149
  · exact FacP1.primeP20233
  · exact FacP24.primeP98605415761830028136093

private theorem hprime_1341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5171, 1), (1374688889968316074865999277832831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5171
  · exact FacP30.primeP1374688889968316074865999277832831

private theorem hprime_1342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (719, 1), (1019, 1), (624731, 1), (224129412034531476180679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP719
  · exact FacP0.primeP1019
  · exact FacP5.primeP624731
  · exact FacP25.primeP224129412034531476180679

private theorem hprime_1343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (319159, 1), (41372778149, 1), (283760077687059353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP4.primeP319159
  · exact FacP13.primeP41372778149
  · exact FacP21.primeP283760077687059353

private theorem hprime_1344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (193, 1), (10354133609, 1), (106383651099295112317387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP193
  · exact FacP13.primeP10354133609
  · exact FacP24.primeP106383651099295112317387

private theorem hprime_1345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (383, 1), (5529118646367763575794886181153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP383
  · exact FacP29.primeP5529118646367763575794886181153

private theorem hprime_1346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (945393671797109, 1), (617854808913140275247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP945393671797109
  · exact FacP23.primeP617854808913140275247

private theorem hprime_1347 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (101, 1), (4731917361309883210840224775534147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP30.primeP4731917361309883210840224775534147

private theorem hprime_1348 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (83717, 1), (450399571, 1), (25280630597, 1), (136616105657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP83717
  · exact FacP11.primeP450399571
  · exact FacP13.primeP25280630597
  · exact FacP14.primeP136616105657

private theorem hprime_1349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7104271409484619553453875472641389727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7104271409484619553453875472641389727

private theorem hprime_1350 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (47, 1), (449, 1), (31701016703416125605844984852647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP449
  · exact FacP29.primeP31701016703416125605844984852647

private theorem hprime_1351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (71, 1), (317, 1), (1997881053761, 1), (78781876760831131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP71
  · exact FacP0.primeP317
  · exact FacP16.primeP1997881053761
  · exact FacP20.primeP78781876760831131

private theorem hprime_1352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7102728145431211923086927614309001591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7102728145431211923086927614309001591

private theorem hprime_1353 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (424573, 1), (769702236607, 1), (15933988545542581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP424573
  · exact FacP15.primeP769702236607
  · exact FacP20.primeP15933988545542581

private theorem hprime_1354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (821, 1), (116985905831127336656962372213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP0.primeP821
  · exact FacP28.primeP116985905831127336656962372213

private theorem hprime_1355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (3251, 1), (10536358004581742321520672563617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP3251
  · exact FacP29.primeP10536358004581742321520672563617

private theorem hprime_1356 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (25031, 1), (415814083, 1), (266062377325186761131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP1.primeP25031
  · exact FacP11.primeP415814083
  · exact FacP23.primeP266062377325186761131

private theorem hprime_1357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (577, 1), (1601, 1), (2377, 1), (78881332461808746995357801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP577
  · exact FacP0.primeP1601
  · exact FacP0.primeP2377
  · exact FacP26.primeP78881332461808746995357801

private theorem hprime_1358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (577, 1), (265871, 1), (4567344515347, 1), (52796245452563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP577
  · exact FacP4.primeP265871
  · exact FacP16.primeP4567344515347
  · exact FacP17.primeP52796245452563

private theorem hprime_1359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (41, 1), (933536304093407267993171098503197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP30.primeP933536304093407267993171098503197

private theorem hprime_1360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5139131, 1), (7090308181919, 1), (91775936919990871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP5139131
  · exact FacP16.primeP7090308181919
  · exact FacP20.primeP91775936919990871

private theorem hprime_1361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1757971, 1), (370017956919941582299173041287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1757971
  · exact FacP28.primeP370017956919941582299173041287

private theorem hprime_1362 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (115879101687911, 1), (33127334119470978337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP115879101687911
  · exact FacP22.primeP33127334119470978337

private theorem hprime_1363 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (650311141031303278582007176241073299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP650311141031303278582007176241073299

private theorem hprime_1364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (431, 1), (1355044394838486658528599332821357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP431
  · exact FacP30.primeP1355044394838486658528599332821357

private theorem hprime_1365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1553, 1), (95188619, 1), (3482987372514724348265429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1553
  · exact FacP9.primeP95188619
  · exact FacP25.primeP3482987372514724348265429

private theorem hprime_1366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (99817, 1), (24399871, 1), (2913930820941134123282183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP99817
  · exact FacP8.primeP24399871
  · exact FacP25.primeP2913930820941134123282183

private theorem hprime_1367 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (734597419, 1), (22895677714999, 1), (421911321952273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP734597419
  · exact FacP17.primeP22895677714999
  · exact FacP18.primeP421911321952273

private theorem hprime_1368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (21839, 1), (1315439198072847448977732828763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP1.primeP21839
  · exact FacP28.primeP1315439198072847448977732828763

private theorem hprime_1369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (40866109788382927, 1), (15904317370294257407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP40866109788382927
  · exact FacP22.primeP15904317370294257407

private theorem hprime_1370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (577, 1), (2131, 1), (6823045429747, 1), (19639694204407643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP577
  · exact FacP0.primeP2131
  · exact FacP16.primeP6823045429747
  · exact FacP20.primeP19639694204407643

private theorem hprime_1371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (938089, 1), (286898621951, 1), (2414666986034772193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP938089
  · exact FacP15.primeP286898621951
  · exact FacP21.primeP2414666986034772193

private theorem hprime_1372 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (1274854354200541, 1), (40333650277178584789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP19.primeP1274854354200541
  · exact FacP22.primeP40333650277178584789

private theorem hprime_1373 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1061108183, 1), (257030272698787881372947369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP1061108183
  · exact FacP26.primeP257030272698787881372947369

private theorem hprime_1374 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (918785201, 1), (707266959194708025230699819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP918785201
  · exact FacP27.primeP707266959194708025230699819

private theorem hprime_1375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (599, 1), (7674750058273, 1), (183372150032429782561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP599
  · exact FacP16.primeP7674750058273
  · exact FacP23.primeP183372150032429782561

private theorem hprime_1376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (1723, 1), (419597, 1), (1896317, 1), (87700458977998801313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP1723
  · exact FacP5.primeP419597
  · exact FacP6.primeP1896317
  · exact FacP23.primeP87700458977998801313

private theorem hprime_1377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (107, 1), (52605874487, 1), (2140220435430364164797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP107
  · exact FacP14.primeP52605874487
  · exact FacP23.primeP2140220435430364164797

private theorem hprime_1378 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (49969872894515451829285651159763521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP49969872894515451829285651159763521

private theorem hprime_1379 : ∀ q e, (q, e) ∈ [(5, 3), (7, 2), (225719240523783691738676233432183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP29.primeP225719240523783691738676233432183

private theorem hprime_1380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8243, 1), (860404646112960923841122665692211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8243
  · exact FacP30.primeP860404646112960923841122665692211

private theorem hprime_1381 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (2137, 1), (423803, 1), (956017865081, 1), (17445514925309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP2137
  · exact FacP5.primeP423803
  · exact FacP15.primeP956017865081
  · exact FacP17.primeP17445514925309

private theorem hprime_1382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (331, 1), (467, 1), (1933, 1), (63783725490022337657812771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP331
  · exact FacP0.primeP467
  · exact FacP0.primeP1933
  · exact FacP26.primeP63783725490022337657812771

private theorem hprime_1383 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2915831, 1), (40411597, 1), (57007739, 1), (15326576209757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP2915831
  · exact FacP9.primeP40411597
  · exact FacP9.primeP57007739
  · exact FacP17.primeP15326576209757

private theorem hprime_1384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3848374757, 1), (1842637335582479923229713903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP3848374757
  · exact FacP27.primeP1842637335582479923229713903

private theorem hprime_1385 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (37, 1), (3509825122743309039228557575154189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP30.primeP3509825122743309039228557575154189

private theorem hprime_1386 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (149, 1), (21187, 1), (20331263, 1), (526172701, 1), (87764475439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP149
  · exact FacP1.primeP21187
  · exact FacP8.primeP20331263
  · exact FacP11.primeP526172701
  · exact FacP14.primeP87764475439

private theorem hprime_1387 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (6738929, 1), (4533595123093360663087524361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP7.primeP6738929
  · exact FacP27.primeP4533595123093360663087524361

private theorem hprime_1388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (137647693, 1), (70382979163908381461086129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP10.primeP137647693
  · exact FacP26.primeP70382979163908381461086129

private theorem hprime_1389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (569, 1), (924816343851931, 1), (464525757669630857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP569
  · exact FacP18.primeP924816343851931
  · exact FacP21.primeP464525757669630857

private theorem hprime_1390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (83, 1), (1297, 1), (84299, 1), (9883589, 1), (3119802294301343323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP1297
  · exact FacP3.primeP84299
  · exact FacP8.primeP9883589
  · exact FacP21.primeP3119802294301343323

private theorem hprime_1391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (247751381, 1), (27005905877836637858314339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP10.primeP247751381
  · exact FacP26.primeP27005905877836637858314339

private theorem hprime_1392 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 1), (1987, 1), (17849903, 1), (62023806199702279205849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP1987
  · exact FacP8.primeP17849903
  · exact FacP24.primeP62023806199702279205849

private theorem hprime_1393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (7547, 1), (8299453, 1), (59736287142620560561387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP7547
  · exact FacP7.primeP8299453
  · exact FacP24.primeP59736287142620560561387

private theorem hprime_1394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (787, 1), (190639, 1), (1523734543694005277627831359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP787
  · exact FacP4.primeP190639
  · exact FacP27.primeP1523734543694005277627831359

private theorem hprime_1395 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (1951, 1), (122480381, 1), (39047203277, 1), (1037796441293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP1951
  · exact FacP10.primeP122480381
  · exact FacP13.primeP39047203277
  · exact FacP15.primeP1037796441293

private theorem hprime_1396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2111, 1), (169780817, 1), (29686227304838851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2111
  · exact FacP10.primeP169780817
  · exact FacP20.primeP29686227304838851

private theorem hprime_1397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1193, 1), (63781, 1), (537067, 1), (12303589, 1), (1290064453524247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1193
  · exact FacP2.primeP63781
  · exact FacP5.primeP537067
  · exact FacP8.primeP12303589
  · exact FacP19.primeP1290064453524247

private theorem hprime_1398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (313, 1), (8009, 1), (1381507, 1), (565475255486303632693199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP313
  · exact FacP0.primeP8009
  · exact FacP6.primeP1381507
  · exact FacP25.primeP565475255486303632693199

private theorem hprime_1399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (614974793387, 1), (11521412019610467808884703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP614974793387
  · exact FacP26.primeP11521412019610467808884703

private theorem hprime_1400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (18787, 1), (19013, 1), (56747, 1), (19340459, 1), (36326760294401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP1.primeP18787
  · exact FacP1.primeP19013
  · exact FacP2.primeP56747
  · exact FacP8.primeP19340459
  · exact FacP17.primeP36326760294401

private theorem hprime_1401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (431, 1), (16436710099128227336860864131022489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP431
  · exact FacP30.primeP16436710099128227336860864131022489

private theorem hprime_1402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (167, 1), (17159, 1), (296583797777, 1), (57221005894878389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP1.primeP17159
  · exact FacP15.primeP296583797777
  · exact FacP20.primeP57221005894878389

private theorem hprime_1403 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (3733, 1), (34038220621897018528755897551489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3733
  · exact FacP29.primeP34038220621897018528755897551489

private theorem hprime_1404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (2141268761, 1), (95192868215269529916851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP12.primeP2141268761
  · exact FacP24.primeP95192868215269529916851

private theorem hprime_1405 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 1), (2197383398075119541113510764438313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP30.primeP2197383398075119541113510764438313

private theorem hprime_1406 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (257, 1), (7741, 1), (335600111505489119150087610863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP257
  · exact FacP0.primeP7741
  · exact FacP28.primeP335600111505489119150087610863

private theorem hprime_1407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (5209, 1), (1357602775159, 1), (4823182217841548993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP5209
  · exact FacP15.primeP1357602775159
  · exact FacP22.primeP4823182217841548993

private theorem hprime_1408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (648010303163657283266022934086863569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP648010303163657283266022934086863569

private theorem hprime_1409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (544673449832563834321220624438290481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP544673449832563834321220624438290481

private theorem hprime_1410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (3345841, 1), (738462271, 1), (464814942740985631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP7.primeP3345841
  · exact FacP11.primeP738462271
  · exact FacP21.primeP464814942740985631

private theorem hprime_1411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (103, 1), (443, 1), (543049408631402584815554448871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP103
  · exact FacP0.primeP443
  · exact FacP28.primeP543049408631402584815554448871

private theorem hprime_1412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (977, 1), (7229, 1), (845654032312220661786392419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP977
  · exact FacP0.primeP7229
  · exact FacP27.primeP845654032312220661786392419

private theorem hprime_1413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (17457697, 1), (6648013477483812772465769003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP8.primeP17457697
  · exact FacP27.primeP6648013477483812772465769003

private theorem hprime_1414 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (97, 1), (953, 1), (2273352820377524062418917033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP97
  · exact FacP0.primeP953
  · exact FacP27.primeP2273352820377524062418917033

private theorem hprime_1415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (54087286225943, 1), (704517571820747121733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP17.primeP54087286225943
  · exact FacP23.primeP704517571820747121733

private theorem hprime_1416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37103643150247, 1), (17458348881645980207507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP37103643150247
  · exact FacP24.primeP17458348881645980207507

private theorem hprime_1417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (607, 1), (3331, 1), (2014867237734061530374190781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP607
  · exact FacP0.primeP3331
  · exact FacP27.primeP2014867237734061530374190781

private theorem hprime_1418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13669, 1), (195193, 1), (2652997305182649391456659797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13669
  · exact FacP4.primeP195193
  · exact FacP27.primeP2652997305182649391456659797

private theorem hprime_1419 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (24861400536828139, 1), (38081310292603913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP20.primeP24861400536828139
  · exact FacP20.primeP38081310292603913

private theorem hprime_1420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (661, 1), (21863, 1), (28231758188357, 1), (1587411334664209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP661
  · exact FacP1.primeP21863
  · exact FacP17.primeP28231758188357
  · exact FacP19.primeP1587411334664209

private theorem hprime_1421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (164609134305652653295879056184937233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP164609134305652653295879056184937233

private theorem hprime_1422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (5571183548829557839900570125585601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP30.primeP5571183548829557839900570125585601

private theorem hprime_1423 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (147759103, 1), (876429585778419843280082561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP147759103
  · exact FacP27.primeP876429585778419843280082561

private theorem hprime_1424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (626887, 1), (3150319, 1), (23734177382182809412679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP626887
  · exact FacP7.primeP3150319
  · exact FacP24.primeP23734177382182809412679

private theorem hprime_1425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (71, 1), (983, 1), (6703, 1), (13411, 1), (3837673997, 1), (625336565387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP71
  · exact FacP0.primeP983
  · exact FacP0.primeP6703
  · exact FacP1.primeP13411
  · exact FacP12.primeP3837673997
  · exact FacP15.primeP625336565387

private theorem hprime_1426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (71329571, 1), (30355373602614098677027811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP9.primeP71329571
  · exact FacP26.primeP30355373602614098677027811

private theorem hprime_1427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (44617249, 1), (2579996978791425279381978367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP9.primeP44617249
  · exact FacP27.primeP2579996978791425279381978367

private theorem hprime_1428 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (1023079, 1), (180365464973, 1), (140306070947619013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1023079
  · exact FacP14.primeP180365464973
  · exact FacP20.primeP140306070947619013

private theorem hprime_1429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4079, 1), (21744345276791, 1), (37610629524572040953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4079
  · exact FacP17.primeP21744345276791
  · exact FacP22.primeP37610629524572040953

private theorem hprime_1430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (10739, 1), (31565041, 1), (2191216397, 1), (871346928032629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP10739
  · exact FacP9.primeP31565041
  · exact FacP12.primeP2191216397
  · exact FacP18.primeP871346928032629

private theorem hprime_1431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (14221, 1), (3417425299586450537621597589013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP14221
  · exact FacP29.primeP3417425299586450537621597589013

private theorem hprime_1432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (148139, 1), (192007, 1), (641197, 1), (10112732327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP148139
  · exact FacP4.primeP192007
  · exact FacP5.primeP641197
  · exact FacP13.primeP10112732327

private theorem hprime_1433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29351591285683, 1), (17527197296526805656037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP29351591285683
  · exact FacP24.primeP17527197296526805656037

private theorem hprime_1434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (131, 1), (240287, 1), (8357815068160035613860367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP131
  · exact FacP4.primeP240287
  · exact FacP26.primeP8357815068160035613860367

private theorem hprime_1435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (382549, 1), (2926865294379825363598138349077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP382549
  · exact FacP29.primeP2926865294379825363598138349077

private theorem hprime_1436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (3541, 1), (1150151, 1), (58169271731, 1), (4336473674293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP3541
  · exact FacP6.primeP1150151
  · exact FacP14.primeP58169271731
  · exact FacP16.primeP4336473674293

private theorem hprime_1437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (74015336270030333531449258855610453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP30.primeP74015336270030333531449258855610453

private theorem hprime_1438 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2050767866751887, 1), (82132678879811242457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP2050767866751887
  · exact FacP22.primeP82132678879811242457

private theorem hprime_1439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3438527, 1), (4814356193239, 1), (2935428244930339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3438527
  · exact FacP16.primeP4814356193239
  · exact FacP19.primeP2935428244930339

private theorem hprime_1440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (10273, 1), (3704572304139101579279522836567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP10273
  · exact FacP29.primeP3704572304139101579279522836567

private theorem hprime_1441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (14431, 1), (12542162082783360188569151875247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP14431
  · exact FacP29.primeP12542162082783360188569151875247

private theorem hprime_1442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (401, 1), (1259, 1), (2341, 1), (8625463765177662156584869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP401
  · exact FacP0.primeP1259
  · exact FacP0.primeP2341
  · exact FacP26.primeP8625463765177662156584869

private theorem hprime_1443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (137, 1), (229, 1), (14321, 1), (7422963786331570351571238947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP137
  · exact FacP0.primeP229
  · exact FacP1.primeP14321
  · exact FacP27.primeP7422963786331570351571238947

private theorem hprime_1444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3457, 1), (187105915287585576498510272791859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3457
  · exact FacP29.primeP187105915287585576498510272791859

private theorem hprime_1445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (113, 1), (28010631707621, 1), (60385535424934693471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP113
  · exact FacP17.primeP28010631707621
  · exact FacP22.primeP60385535424934693471

private theorem hprime_1446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (919, 1), (23918221808542438036621552670791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP919
  · exact FacP29.primeP23918221808542438036621552670791

private theorem hprime_1447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (103, 1), (1673453, 1), (316545653947, 1), (9968610233453381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP103
  · exact FacP6.primeP1673453
  · exact FacP15.primeP316545653947
  · exact FacP19.primeP9968610233453381

private theorem hprime_1448 : ∀ q e, (q, e) ∈ [(5, 4), (7, 2), (271, 1), (3371, 1), (4171254802422876984070528811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP271
  · exact FacP0.primeP3371
  · exact FacP27.primeP4171254802422876984070528811

private theorem hprime_1449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29021, 1), (2649307, 1), (8408430844305165615348161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP29021
  · exact FacP6.primeP2649307
  · exact FacP26.primeP8408430844305165615348161

private theorem hprime_1450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6467195681, 1), (1093145911298302760032366907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP6467195681
  · exact FacP27.primeP1093145911298302760032366907

private theorem hprime_1451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (37, 1), (3371, 1), (1517439518466045292065783431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP3371
  · exact FacP27.primeP1517439518466045292065783431

private theorem hprime_1452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191, 1), (64439, 1), (535186400004243961787918137067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP191
  · exact FacP2.primeP64439
  · exact FacP28.primeP535186400004243961787918137067

private theorem hprime_1453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (47, 1), (257, 1), (2237, 1), (3628987, 1), (70771853854023934207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP257
  · exact FacP0.primeP2237
  · exact FacP7.primeP3628987
  · exact FacP22.primeP70771853854023934207

private theorem hprime_1454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97607, 1), (168743, 1), (24290039, 1), (1615515062148725851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP97607
  · exact FacP4.primeP168743
  · exact FacP8.primeP24290039
  · exact FacP21.primeP1615515062148725851

private theorem hprime_1455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (277, 1), (613, 1), (1308731, 1), (4235242859, 1), (7509020766764047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP277
  · exact FacP0.primeP613
  · exact FacP6.primeP1308731
  · exact FacP12.primeP4235242859
  · exact FacP19.primeP7509020766764047

private theorem hprime_1456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3259, 1), (340768339489, 1), (525570424497654702707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3259
  · exact FacP15.primeP340768339489
  · exact FacP23.primeP525570424497654702707

private theorem hprime_1457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1323104851163, 1), (488339410048367532542039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP1323104851163
  · exact FacP25.primeP488339410048367532542039

private theorem hprime_1458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (101, 1), (5520637, 1), (19639807088158466645055821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP101
  · exact FacP7.primeP5520637
  · exact FacP26.primeP19639807088158466645055821

private theorem hprime_1459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (311, 1), (6797234563412833574495341836269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP311
  · exact FacP29.primeP6797234563412833574495341836269

private theorem hprime_1460 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (3408564157, 1), (7581512059485538425830599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP3408564157
  · exact FacP26.primeP7581512059485538425830599

private theorem hprime_1461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (487, 1), (569, 1), (581351, 1), (43863335930788106028534937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP487
  · exact FacP0.primeP569
  · exact FacP5.primeP581351
  · exact FacP26.primeP43863335930788106028534937

private theorem hprime_1462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (48567627182796128340437634745929037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP48567627182796128340437634745929037

private theorem hprime_1463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (51621117083859077, 1), (12513388928608243327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP20.primeP51621117083859077
  · exact FacP22.primeP12513388928608243327

private theorem hprime_1464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (463, 1), (3444346746066699638867351920849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP463
  · exact FacP29.primeP3444346746066699638867351920849

private theorem hprime_1465 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (227, 1), (39984547, 1), (14230391085226200095966723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP9.primeP39984547
  · exact FacP26.primeP14230391085226200095966723

private theorem hprime_1466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2280364661, 1), (857437662827131287839670371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP2280364661
  · exact FacP27.primeP857437662827131287839670371

private theorem hprime_1467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (73, 1), (27733, 1), (690713650657635852999712073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP73
  · exact FacP1.primeP27733
  · exact FacP27.primeP690713650657635852999712073

private theorem hprime_1468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (492551, 1), (75508989363481, 1), (549652450235393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP5.primeP492551
  · exact FacP17.primeP75508989363481
  · exact FacP18.primeP549652450235393

private theorem hprime_1469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (233, 1), (64271, 1), (2329060241, 1), (3447797161130368369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP233
  · exact FacP2.primeP64271
  · exact FacP12.primeP2329060241
  · exact FacP21.primeP3447797161130368369

private theorem hprime_1470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (877, 1), (748695091, 1), (35944209601, 1), (582027537647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP877
  · exact FacP11.primeP748695091
  · exact FacP13.primeP35944209601
  · exact FacP15.primeP582027537647

private theorem hprime_1471 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (102847073291305933092155078210967943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP102847073291305933092155078210967943

private theorem hprime_1472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (577929522866626909791999489749928343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP577929522866626909791999489749928343

private theorem hprime_1473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (83, 1), (8097347, 1), (11094011, 1), (736140791, 1), (46695745199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP83
  · exact FacP7.primeP8097347
  · exact FacP8.primeP11094011
  · exact FacP11.primeP736140791
  · exact FacP14.primeP46695745199

private theorem hprime_1474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (1123, 1), (106589151660759723545537485578253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP1123
  · exact FacP29.primeP106589151660759723545537485578253

private theorem hprime_1475 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (619, 1), (11743, 1), (3551824105182013173257000537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP619
  · exact FacP1.primeP11743
  · exact FacP27.primeP3551824105182013173257000537

private theorem hprime_1476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (99119, 1), (791651148655319, 1), (8225037964272817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP99119
  · exact FacP18.primeP791651148655319
  · exact FacP19.primeP8225037964272817

private theorem hprime_1477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (310567, 1), (2961289, 1), (157321237, 1), (335569328290849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP310567
  · exact FacP7.primeP2961289
  · exact FacP10.primeP157321237
  · exact FacP18.primeP335569328290849

private theorem hprime_1478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1187, 1), (211897825163, 1), (584620247097009650951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1187
  · exact FacP14.primeP211897825163
  · exact FacP23.primeP584620247097009650951

private theorem hprime_1479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (5659, 1), (140829151, 1), (169661237, 1), (16549963183753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP5659
  · exact FacP10.primeP140829151
  · exact FacP10.primeP169661237
  · exact FacP17.primeP16549963183753

private theorem hprime_1480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (521, 1), (8109443, 1), (41495849711895424085438453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP521
  · exact FacP7.primeP8109443
  · exact FacP26.primeP41495849711895424085438453

private theorem hprime_1481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (307, 1), (2707, 1), (6375769, 1), (1332427587871155444317057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP307
  · exact FacP0.primeP2707
  · exact FacP7.primeP6375769
  · exact FacP25.primeP1332427587871155444317057

private theorem hprime_1482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (77040631, 1), (28693395400363836014263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP9.primeP77040631
  · exact FacP24.primeP28693395400363836014263

private theorem hprime_1483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (31, 1), (1033, 1), (1423, 1), (2591, 1), (7457, 1), (9907, 1), (36073, 1), (115601, 1), (444109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP1033
  · exact FacP0.primeP1423
  · exact FacP0.primeP2591
  · exact FacP0.primeP7457
  · exact FacP1.primeP9907
  · exact FacP2.primeP36073
  · exact FacP3.primeP115601
  · exact FacP5.primeP444109

private theorem hprime_1484 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (131, 1), (421241, 1), (49744789688101799687033819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP131
  · exact FacP5.primeP421241
  · exact FacP26.primeP49744789688101799687033819

private theorem hprime_1485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (99173, 1), (391159, 1), (3500671, 1), (3503656949653663163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP99173
  · exact FacP5.primeP391159
  · exact FacP7.primeP3500671
  · exact FacP21.primeP3503656949653663163

private theorem hprime_1486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1201, 1), (86143, 1), (137993, 1), (45180244033893018175087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1201
  · exact FacP3.primeP86143
  · exact FacP3.primeP137993
  · exact FacP24.primeP45180244033893018175087

private theorem hprime_1487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (107, 1), (1453, 1), (116379829, 1), (5809614581, 1), (20103224849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP107
  · exact FacP0.primeP1453
  · exact FacP10.primeP116379829
  · exact FacP12.primeP5809614581
  · exact FacP13.primeP20103224849

private theorem hprime_1488 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (98299, 1), (1855921, 1), (707062049836234945288091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP98299
  · exact FacP6.primeP1855921
  · exact FacP25.primeP707062049836234945288091

private theorem hprime_1489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (3931, 1), (942044649228451953007255724263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP3931
  · exact FacP28.primeP942044649228451953007255724263

private theorem hprime_1490 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 2), (4944343, 1), (18950233, 1), (438864061507840277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP7.primeP4944343
  · exact FacP8.primeP18950233
  · exact FacP21.primeP438864061507840277

private theorem hprime_1491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (79, 1), (130175167, 1), (4823794108078585528088527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP10.primeP130175167
  · exact FacP26.primeP4823794108078585528088527

private theorem hprime_1492 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (10495792462596666821673382870082209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP10495792462596666821673382870082209

private theorem hprime_1493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (349, 1), (547, 1), (794779, 1), (4250225341557472537633577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP349
  · exact FacP0.primeP547
  · exact FacP5.primeP794779
  · exact FacP25.primeP4250225341557472537633577

private theorem hprime_1494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (125311, 1), (5495449109803, 1), (19707350112136573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP3.primeP125311
  · exact FacP16.primeP5495449109803
  · exact FacP20.primeP19707350112136573

private theorem hprime_1495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (201709, 1), (1303600048733, 1), (532900633522722659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP4.primeP201709
  · exact FacP15.primeP1303600048733
  · exact FacP21.primeP532900633522722659

private theorem hprime_1496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12569, 1), (1969249, 1), (5067210536587, 1), (5141052187321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12569
  · exact FacP6.primeP1969249
  · exact FacP16.primeP5067210536587
  · exact FacP16.primeP5141052187321

private theorem hprime_1497 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (19, 1), (23, 1), (293, 1), (2891201, 1), (96393257, 1), (594301551428603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP7.primeP2891201
  · exact FacP9.primeP96393257
  · exact FacP18.primeP594301551428603

private theorem hprime_1498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (49463, 1), (156229, 1), (23413522701538225963197629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP49463
  · exact FacP3.primeP156229
  · exact FacP26.primeP23413522701538225963197629

private theorem hprime_1499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (690515677, 1), (4821758915516545203083139317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP690515677
  · exact FacP27.primeP4821758915516545203083139317

private theorem hprime_1500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (1069, 1), (1596277, 1), (2094721, 1), (3127008068539330267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1069
  · exact FacP6.primeP1596277
  · exact FacP6.primeP2094721
  · exact FacP21.primeP3127008068539330267

private theorem hprime_1501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (521, 1), (28949, 1), (442450087, 1), (490293520820376991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP521
  · exact FacP2.primeP28949
  · exact FacP11.primeP442450087
  · exact FacP21.primeP490293520820376991

private theorem hprime_1502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (263, 1), (476348606509, 1), (820831360380682640257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP263
  · exact FacP15.primeP476348606509
  · exact FacP23.primeP820831360380682640257

private theorem hprime_1503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2473, 1), (260587935368100358616139314308049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2473
  · exact FacP29.primeP260587935368100358616139314308049

private theorem hprime_1504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (197, 1), (8647, 1), (30111694970468063859329603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP197
  · exact FacP0.primeP8647
  · exact FacP26.primeP30111694970468063859329603

private theorem hprime_1505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7053432209736568895060454847767250039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7053432209736568895060454847767250039

private theorem hprime_1506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3590911, 1), (37261643, 1), (4814296965753722998451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP3590911
  · exact FacP9.primeP37261643
  · exact FacP24.primeP4814296965753722998451

private theorem hprime_1507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (2689, 1), (32603, 1), (66529, 1), (202899078547316508541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP2689
  · exact FacP2.primeP32603
  · exact FacP3.primeP66529
  · exact FacP23.primeP202899078547316508541

private theorem hprime_1508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (371152340937319017693460429378462037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP371152340937319017693460429378462037

private theorem hprime_1509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (53, 1), (3573257752531, 1), (606747483512850956131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP16.primeP3573257752531
  · exact FacP23.primeP606747483512850956131

private theorem hprime_1510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (32257, 1), (758071, 1), (136104293607367767679763917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP32257
  · exact FacP5.primeP758071
  · exact FacP26.primeP136104293607367767679763917

private theorem hprime_1511 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (71, 1), (647, 1), (2803838644234259368802216494921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP647
  · exact FacP29.primeP2803838644234259368802216494921

private theorem hprime_1512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (14947, 1), (6043505243, 1), (28266997202327504923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP1.primeP14947
  · exact FacP12.primeP6043505243
  · exact FacP22.primeP28266997202327504923

private theorem hprime_1513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (37, 1), (47, 1), (59, 1), (13163, 1), (36677800800248499873587063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP0.primeP59
  · exact FacP1.primeP13163
  · exact FacP26.primeP36677800800248499873587063

private theorem hprime_1514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (67, 1), (4729, 1), (584610683, 1), (182966837385622135753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP4729
  · exact FacP11.primeP584610683
  · exact FacP23.primeP182966837385622135753

private theorem hprime_1515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (463753, 1), (15201998798161258926778971742261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP463753
  · exact FacP29.primeP15201998798161258926778971742261

private theorem hprime_1516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (43, 1), (787, 1), (124777, 1), (41623210787, 1), (116738150035699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP0.primeP787
  · exact FacP3.primeP124777
  · exact FacP13.primeP41623210787
  · exact FacP18.primeP116738150035699

private theorem hprime_1517 : ∀ q e, (q, e) ∈ [(7, 1), (17, 2), (23, 1), (251, 1), (47791, 1), (7592719, 1), (473845213, 1), (1288494913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP2.primeP47791
  · exact FacP7.primeP7592719
  · exact FacP11.primeP473845213
  · exact FacP11.primeP1288494913

private theorem hprime_1518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1522074523, 1), (4631060707186268690039090797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP1522074523
  · exact FacP27.primeP4631060707186268690039090797

private theorem hprime_1519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (163, 1), (6173, 1), (1827599687729, 1), (64964446535574073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP163
  · exact FacP0.primeP6173
  · exact FacP16.primeP1827599687729
  · exact FacP20.primeP64964446535574073

private theorem hprime_1520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (799275989287441, 1), (7973329866997542389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP18.primeP799275989287441
  · exact FacP22.primeP7973329866997542389

private theorem hprime_1521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (89, 1), (127, 1), (6473543, 1), (1567953626622129276796351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP89
  · exact FacP0.primeP127
  · exact FacP7.primeP6473543
  · exact FacP25.primeP1567953626622129276796351

private theorem hprime_1522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (13709, 1), (46946506324285951642867317528443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP13709
  · exact FacP29.primeP46946506324285951642867317528443

private theorem hprime_1523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (997319, 1), (1417979, 1), (455081194899488816896373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP997319
  · exact FacP6.primeP1417979
  · exact FacP25.primeP455081194899488816896373

private theorem hprime_1524 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (478739, 1), (31462531, 1), (371509504911636700703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP478739
  · exact FacP9.primeP31462531
  · exact FacP23.primeP371509504911636700703

private theorem hprime_1525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (8144567845830344612769434768497571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP30.primeP8144567845830344612769434768497571

private theorem hprime_1526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (881, 1), (7998312980963896539935291018407667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP881
  · exact FacP30.primeP7998312980963896539935291018407667

private theorem hprime_1527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (47, 1), (6841, 1), (119267, 1), (1776691150543359603491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP47
  · exact FacP0.primeP6841
  · exact FacP3.primeP119267
  · exact FacP23.primeP1776691150543359603491

private theorem hprime_1528 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (43, 1), (1039, 1), (10240281691, 1), (16541795535266872547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP1039
  · exact FacP13.primeP10240281691
  · exact FacP22.primeP16541795535266872547

private theorem hprime_1529 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (163757149, 1), (3261234497, 1), (1245691874249664521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP163757149
  · exact FacP12.primeP3261234497
  · exact FacP21.primeP1245691874249664521

private theorem hprime_1530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (21401, 1), (912490231, 1), (4667875417, 1), (278276894743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP21401
  · exact FacP11.primeP912490231
  · exact FacP12.primeP4667875417
  · exact FacP15.primeP278276894743

private theorem hprime_1531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (1201, 1), (2970943, 1), (636978664700902398734627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP0.primeP1201
  · exact FacP7.primeP2970943
  · exact FacP25.primeP636978664700902398734627

private theorem hprime_1532 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (79, 1), (197, 1), (1959082118510769125442944243587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP197
  · exact FacP28.primeP1959082118510769125442944243587

private theorem hprime_1533 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (17, 1), (23, 1), (463, 1), (4603, 1), (230479, 1), (692439034396861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP463
  · exact FacP0.primeP4603
  · exact FacP4.primeP230479
  · exact FacP18.primeP692439034396861

private theorem hprime_1534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (9421, 1), (1085967647, 1), (21962540773039409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP1.primeP9421
  · exact FacP11.primeP1085967647
  · exact FacP20.primeP21962540773039409

private theorem hprime_1535 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (13, 1), (23, 1), (71, 1), (104977703939, 1), (259113386377863659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP14.primeP104977703939
  · exact FacP21.primeP259113386377863659

private theorem hprime_1536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (89, 1), (6379, 1), (14336146676490075786055059013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP89
  · exact FacP0.primeP6379
  · exact FacP27.primeP14336146676490075786055059013

private theorem hprime_1537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (410913718521528463, 1), (1564656229067825083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP21.primeP410913718521528463
  · exact FacP21.primeP1564656229067825083

private theorem hprime_1538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (590237099, 1), (134066702656007052275356517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP11.primeP590237099
  · exact FacP26.primeP134066702656007052275356517

private theorem hprime_1539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (255737429677921, 1), (61074748576420031237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP18.primeP255737429677921
  · exact FacP22.primeP61074748576420031237

private theorem hprime_1540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (37815670723655559447820260499967051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP37815670723655559447820260499967051

private theorem hprime_1541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (22041106200391, 1), (319489559302822096700509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP22041106200391
  · exact FacP25.primeP319489559302822096700509

private theorem hprime_1542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1709, 1), (289987, 1), (97830235148887485108000427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1709
  · exact FacP4.primeP289987
  · exact FacP26.primeP97830235148887485108000427

private theorem hprime_1543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1925557, 1), (67725269, 1), (4928513077501968488351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1925557
  · exact FacP9.primeP67725269
  · exact FacP24.primeP4928513077501968488351

private theorem hprime_1544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (6324107, 1), (395248928155143174888745423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP7.primeP6324107
  · exact FacP27.primeP395248928155143174888745423

private theorem hprime_1545 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (13, 1), (13839673636087237, 1), (528022284276351233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP19.primeP13839673636087237
  · exact FacP21.primeP528022284276351233

private theorem hprime_1546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (113, 1), (509, 1), (12473, 1), (27177405939541787014910977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP113
  · exact FacP0.primeP509
  · exact FacP1.primeP12473
  · exact FacP26.primeP27177405939541787014910977

private theorem hprime_1547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (956647079747, 1), (63262965919206762004097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP15.primeP956647079747
  · exact FacP24.primeP63262965919206762004097

private theorem hprime_1548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 2), (431, 1), (927534020333, 1), (2614444167360107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP431
  · exact FacP15.primeP927534020333
  · exact FacP19.primeP2614444167360107

private theorem hprime_1549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1823, 1), (352483387271467050774329523936653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1823
  · exact FacP29.primeP352483387271467050774329523936653

private theorem hprime_1550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (642504928334742321721294772745455257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP642504928334742321721294772745455257

private theorem hprime_1551 : ∀ q e, (q, e) ∈ [(5, 3), (7, 3), (263, 1), (1571, 1), (679639, 1), (22814203, 1), (107138900437423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP263
  · exact FacP0.primeP1571
  · exact FacP5.primeP679639
  · exact FacP8.primeP22814203
  · exact FacP18.primeP107138900437423

private theorem hprime_1552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8101, 1), (404533, 1), (196050335149264324518519971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP8101
  · exact FacP5.primeP404533
  · exact FacP26.primeP196050335149264324518519971

private theorem hprime_1553 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (3932066041, 1), (6535318980312816906220399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP3932066041
  · exact FacP26.primeP6535318980312816906220399

private theorem hprime_1554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (109, 1), (821851, 1), (1916343551632318444778644727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP109
  · exact FacP5.primeP821851
  · exact FacP27.primeP1916343551632318444778644727

private theorem hprime_1555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (22483, 1), (219525899, 1), (130143482620241142133687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP22483
  · exact FacP10.primeP219525899
  · exact FacP25.primeP130143482620241142133687

private theorem hprime_1556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (599, 1), (6678993413, 1), (830831370962121529169321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP599
  · exact FacP12.primeP6678993413
  · exact FacP25.primeP830831370962121529169321

private theorem hprime_1557 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (167, 1), (173, 1), (229, 1), (19413178583841585518319902353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP173
  · exact FacP0.primeP229
  · exact FacP27.primeP19413178583841585518319902353

private theorem hprime_1558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (127, 1), (907651351, 1), (3213137705951784182911897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP127
  · exact FacP11.primeP907651351
  · exact FacP25.primeP3213137705951784182911897

private theorem hprime_1559 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (53, 1), (587, 1), (6469, 1), (197807, 1), (248128767636408926737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP0.primeP6469
  · exact FacP4.primeP197807
  · exact FacP23.primeP248128767636408926737

private theorem hprime_1560 : ∀ q e, (q, e) ∈ [(5, 3), (7, 2), (23, 1), (56629754146645249923236908306769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP56629754146645249923236908306769

private theorem hprime_1561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (599, 1), (886367, 1), (1209188406645549186486759211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP599
  · exact FacP5.primeP886367
  · exact FacP27.primeP1209188406645549186486759211

private theorem hprime_1562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (22909974237277, 1), (288882841558734101801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP17.primeP22909974237277
  · exact FacP23.primeP288882841558734101801

private theorem hprime_1563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11399, 1), (5373889, 1), (114843936251558021432188337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11399
  · exact FacP7.primeP5373889
  · exact FacP26.primeP114843936251558021432188337

private theorem hprime_1564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (48457184990452028846826091930553311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP48457184990452028846826091930553311

private theorem hprime_1565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (163, 1), (306591375616763902133278490465111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP163
  · exact FacP29.primeP306591375616763902133278490465111

private theorem hprime_1566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (71, 1), (811, 1), (7268509, 1), (4746384171812581248259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP811
  · exact FacP7.primeP7268509
  · exact FacP24.primeP4746384171812581248259

private theorem hprime_1567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (4392660994276768644631494070729213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP4392660994276768644631494070729213

private theorem hprime_1568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 1), (38055780926312405183729107415101549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP30.primeP38055780926312405183729107415101549

private theorem hprime_1569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (355261844389, 1), (19794704107718987483969021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP355261844389
  · exact FacP26.primeP19794704107718987483969021

private theorem hprime_1570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (4231, 1), (18258354313966609690836855853447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP4231
  · exact FacP29.primeP18258354313966609690836855853447

private theorem hprime_1571 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (167, 1), (283, 1), (547, 1), (33243277, 1), (7984613459688630451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP283
  · exact FacP0.primeP547
  · exact FacP9.primeP33243277
  · exact FacP22.primeP7984613459688630451

private theorem hprime_1572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (367, 1), (947, 1), (50385743, 1), (120526495843414196659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP367
  · exact FacP0.primeP947
  · exact FacP9.primeP50385743
  · exact FacP23.primeP120526495843414196659

private theorem hprime_1573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (137650613063, 1), (757083635797, 1), (2451732264043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP14.primeP137650613063
  · exact FacP15.primeP757083635797
  · exact FacP16.primeP2451732264043

private theorem hprime_1574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (25037, 1), (445339, 1), (174920525313287192771813777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP25037
  · exact FacP5.primeP445339
  · exact FacP26.primeP174920525313287192771813777

private theorem hprime_1575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (25214071468240951, 1), (1858366190257823819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP25214071468240951
  · exact FacP21.primeP1858366190257823819

private theorem hprime_1576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (178819, 1), (953551, 1), (19161938591, 1), (14825857237967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP178819
  · exact FacP5.primeP953551
  · exact FacP13.primeP19161938591
  · exact FacP17.primeP14825857237967

private theorem hprime_1577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (596423, 1), (24581341, 1), (88368821, 1), (648677099087203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP596423
  · exact FacP8.primeP24581341
  · exact FacP9.primeP88368821
  · exact FacP18.primeP648677099087203

private theorem hprime_1578 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (19, 1), (2240022862859897, 1), (3121209522683785067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP19.primeP2240022862859897
  · exact FacP21.primeP3121209522683785067

private theorem hprime_1579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10220033, 1), (687752046956981719950915589111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP10220033
  · exact FacP28.primeP687752046956981719950915589111

private theorem hprime_1580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (641060049007424308407443869696236817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP641060049007424308407443869696236817

private theorem hprime_1581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (139, 1), (285064326365584247425351228923121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP139
  · exact FacP29.primeP285064326365584247425351228923121

private theorem hprime_1582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (137999, 1), (74803047384859, 1), (62099367537998983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP137999
  · exact FacP17.primeP74803047384859
  · exact FacP20.primeP62099367537998983

private theorem hprime_1583 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (59, 1), (71, 1), (199, 1), (277, 1), (613, 1), (1123, 1), (4421, 1), (5717, 1), (10903, 1), (19439549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP59
  · exact FacP0.primeP71
  · exact FacP0.primeP199
  · exact FacP0.primeP277
  · exact FacP0.primeP613
  · exact FacP0.primeP1123
  · exact FacP0.primeP4421
  · exact FacP0.primeP5717
  · exact FacP1.primeP10903
  · exact FacP8.primeP19439549

private theorem hprime_1584 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (80687, 1), (54787088954280514266184547849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP3.primeP80687
  · exact FacP28.primeP54787088954280514266184547849

private theorem hprime_1585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (640915650530414092394300578748386333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP640915650530414092394300578748386333

private theorem hprime_1586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (18983273, 1), (539817258889, 1), (14446185424063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP8.primeP18983273
  · exact FacP15.primeP539817258889
  · exact FacP17.primeP14446185424063

private theorem hprime_1587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (7494251159766367, 1), (174530494857798383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP19.primeP7494251159766367
  · exact FacP20.primeP174530494857798383

private theorem hprime_1588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (269, 1), (181247051, 1), (123957921751058859540163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP269
  · exact FacP10.primeP181247051
  · exact FacP25.primeP123957921751058859540163

private theorem hprime_1589 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (31, 1), (199, 1), (3257, 1), (205818736157, 1), (79865080569031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP199
  · exact FacP0.primeP3257
  · exact FacP14.primeP205818736157
  · exact FacP17.primeP79865080569031

private theorem hprime_1590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (61, 1), (1069, 1), (514639, 1), (2697661, 1), (19980182355090437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP1069
  · exact FacP5.primeP514639
  · exact FacP6.primeP2697661
  · exact FacP20.primeP19980182355090437

private theorem hprime_1591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (47, 2), (5149081020169753, 1), (14430199341496963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP19.primeP5149081020169753
  · exact FacP19.primeP14430199341496963

private theorem hprime_1592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (53, 1), (337, 1), (734401, 1), (5125544800596808351723369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP5.primeP734401
  · exact FacP26.primeP5125544800596808351723369

private theorem hprime_1593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (59, 1), (223, 1), (719, 1), (9539, 1), (28621, 1), (53263667, 1), (3928679789173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP59
  · exact FacP0.primeP223
  · exact FacP0.primeP719
  · exact FacP1.primeP9539
  · exact FacP2.primeP28621
  · exact FacP9.primeP53263667
  · exact FacP16.primeP3928679789173

private theorem hprime_1594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (13628823946720189453598610463328309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP30.primeP13628823946720189453598610463328309

private theorem hprime_1595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (113, 1), (2927, 1), (55912179953771, 1), (22344302135741077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP113
  · exact FacP0.primeP2927
  · exact FacP17.primeP55912179953771
  · exact FacP20.primeP22344302135741077

private theorem hprime_1596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (3499, 1), (411557957916050004516803741573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP0.primeP3499
  · exact FacP28.primeP411557957916050004516803741573

private theorem hprime_1597 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (37, 1), (233, 1), (1889, 1), (2083, 1), (3775662568811090443912291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP233
  · exact FacP0.primeP1889
  · exact FacP0.primeP2083
  · exact FacP25.primeP3775662568811090443912291

private theorem hprime_1598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (50250401, 1), (613271257, 1), (6515979991, 1), (16529285713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP50250401
  · exact FacP11.primeP613271257
  · exact FacP12.primeP6515979991
  · exact FacP13.primeP16529285713

private theorem hprime_1599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (26630214321503396618661179699173451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP26630214321503396618661179699173451

def facTablePart_03 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 10458591313, Q := 9955814400, lo := 1591476, hi := 3182949, k := 821896159105, N0 := 1710935415682968586026068448828448895, pe := [(5, 1), (7, 1), (1433, 1), (15271, 1), (87277, 1), (10526851, 1), (2431384359573677, 1)], hprime := hprime_1200, heq := rfl },
  { C := 125067215, D := 65691648, P := 17446177279, Q := 16607485440, lo := 1591850, hi := 3183698, k := 1370698402255, N0 := 4760886121461826891829968323687364145, pe := [(5, 1), (7, 1), (13, 1), (271, 1), (297403, 1), (129826025215785068929333963, 1)], hprime := hprime_1201, heq := rfl },
  { C := 125067215, D := 65691648, P := 6733618231, Q := 6409912320, lo := 1593036, hi := 3186069, k := 528648210055, N0 := 709225285468265567255113367176378745, pe := [(5, 1), (7, 1), (23, 1), (29, 2), (857, 1), (2161, 1), (146057, 1), (3872882934519560141, 1)], hprime := hprime_1202, heq := rfl },
  { C := 125067215, D := 65691648, P := 184037131771, Q := 175189896000, lo := 1594508, hi := 3189014, k := 14435190228235, N0 := 529783151897598551235820707271572011765, pe := [(5, 1), (7, 1), (17, 2), (23, 1), (2277217012605465628901634280863857, 1)], hprime := hprime_1203, heq := rfl },
  { C := 125067215, D := 65691648, P := 8342052331, Q := 7941024000, lo := 1594525, hi := 3189048, k := 654312675835, N0 := 1088511571857987866067958469491484165, pe := [(5, 1), (7, 2), (13, 1), (1217053, 1), (15723313, 1), (1113551071, 1), (16038358711, 1)], hprime := hprime_1204, heq := rfl },
  { C := 125067215, D := 65691648, P := 18240313577, Q := 17363445120, lo := 1595316, hi := 3190628, k := 1429978637465, N0 := 5204174265239154210101979930811276135, pe := [(5, 1), (7, 1), (47, 1), (67, 1), (24799, 1), (14810197, 1), (128563036624551554563, 1)], hprime := hprime_1205, heq := rfl },
  { C := 125067215, D := 65691648, P := 184020083561, Q := 175173667200, lo := 1596693, hi := 3193384, k := 14414101538585, N0 := 529685003465925794719817263334441949415, pe := [(5, 1), (7, 1), (23, 1), (347, 1), (6737, 1), (1668803, 1), (168663342585782617190459, 1)], hprime := hprime_1206, heq := rfl },
  { C := 125067215, D := 65691648, P := 151248673, Q := 143977680, lo := 1597081, hi := 3194159, k := 11844277585, N0 := 357824749633922898340101185252015, pe := [(5, 1), (7, 1), (10223564275254939952574319578629, 1)], hprime := hprime_1207, heq := rfl },
  { C := 125067215, D := 65691648, P := 12896124281, Q := 12276167568, lo := 1598159, hi := 3196315, k := 1009213596713, N0 := 2601391096615194789751298517568232407, pe := [(7, 1), (17, 1), (23, 1), (54933322989067, 1), (17301947155789206133, 1)], hprime := hprime_1208, heq := rfl },
  { C := 125067215, D := 65691648, P := 15008942447, Q := 14287416000, lo := 1599651, hi := 3199298, k := 1173461560895, N0 := 3523606595080269086985692173067719105, pe := [(5, 1), (13, 1), (23, 1), (2356927488348006078251299112419879, 1)], hprime := hprime_1209, heq := rfl },
  { C := 125067215, D := 65691648, P := 183996216067, Q := 175150946880, lo := 1599763, hi := 3199523, k := 14384577373075, N0 := 529547610936826091150997064227826441325, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (76597519, 1), (1584121846831, 1), (83405077374889, 1)], hprime := hprime_1210, heq := rfl },
  { C := 125067215, D := 65691648, P := 173463831929, Q := 165124794240, lo := 15999175, hi := 31998348, k := 1355984907305, N0 := 470657363101081801411317976431310427095, pe := [(5, 1), (7, 1), (23, 1), (9857, 1), (9734318651, 1), (6093385597174118648497, 1)], hprime := hprime_1211, heq := rfl },
  { C := 125067215, D := 65691648, P := 183989396783, Q := 175144455360, lo := 1600642, hi := 3201282, k := 14376141897215, N0 := 529508359201778066321387997855657705985, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (71, 1), (174800520663531002692574808277279, 1)], hprime := hprime_1212, heq := rfl },
  { C := 125067215, D := 65691648, P := 126519397811, Q := 120437217600, lo := 1601294, hi := 3202586, k := 9881658343235, N0 := 250381053062282270411922297378036760765, pe := [(5, 1), (7, 1), (47, 1), (152207327089533295083235439135584657, 1)], hprime := hprime_1213, heq := rfl },
  { C := 125067215, D := 65691648, P := 173460422287, Q := 165121548480, lo := 16048780, hi := 32097557, k := 1351767169375, N0 := 470638860509400584883325497982718437025, pe := [(5, 2), (7, 1), (23, 1), (8081, 1), (14469608890400858539687081282841, 1)], hprime := hprime_1214, heq := rfl },
  { C := 125067215, D := 65691648, P := 183955300363, Q := 175111997760, lo := 1605055, hi := 3210107, k := 14333964517915, N0 := 529312122348312450107034983716766285285, pe := [(5, 1), (7, 1), (23, 1), (1583, 1), (11121953, 1), (37346851056908003790575663, 1)], hprime := hprime_1215, heq := rfl },
  { C := 125067215, D := 65691648, P := 50881754359, Q := 48435710400, lo := 1605174, hi := 3210344, k := 3964459238215, N0 := 40495930521547185677384490943850265785, pe := [(5, 1), (7, 1), (5413, 1), (2785799533997357, 1), (76728277707738611, 1)], hprime := hprime_1216, heq := rfl },
  { C := 125067215, D := 65691648, P := 126502279081, Q := 120420921600, lo := 1606003, hi := 3212003, k := 9851352164185, N0 := 250313301480477608278543506458823579815, pe := [(5, 1), (7, 1), (31981, 1), (38693, 1), (21831907813, 1), (264727923088102121, 1)], hprime := hprime_1217, heq := rfl },
  { C := 125067215, D := 65691648, P := 183945071437, Q := 175102260480, lo := 1606384, hi := 3212764, k := 14321311304125, N0 := 529253258384349480321179082734733342275, pe := [(5, 2), (7, 1), (23, 3), (6427, 1), (38675299345976907891598679857, 1)], hprime := hprime_1218, heq := rfl },
  { C := 125067215, D := 65691648, P := 10579165343, Q := 10070592000, lo := 1607357, hi := 3214710, k := 823157702255, N0 := 1750612551689278581546118209838137745, pe := [(5, 1), (7, 1), (30921853, 1), (15073231523113, 1), (107312450576063, 1)], hprime := hprime_1219, heq := rfl },
  { C := 125067215, D := 65691648, P := 7757011789, Q := 7384104000, lo := 16074191, hi := 32148380, k := 60354386365, N0 := 941186931090056559080407090401453635, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (467, 1), (2287, 1), (84208049948018102503848991, 1)], hprime := hprime_1220, heq := rfl },
  { C := 125067215, D := 65691648, P := 86709905791, Q := 82541491200, lo := 1608888, hi := 3217773, k := 6740418253135, N0 := 117604694155776866561758289786134834865, pe := [(5, 1), (7, 1), (114713, 1), (4037933, 1), (49237529101, 1), (147329127093691, 1)], hprime := hprime_1221, heq := rfl },
  { C := 125067215, D := 65691648, P := 66352481323, Q := 63162711360, lo := 1609687, hi := 3219372, k := 5155366317115, N0 := 68865477759128693849385848201055622085, pe := [(5, 1), (7, 1), (29, 1), (1093, 1), (33053, 1), (227407, 1), (16294093, 1), (506839504044241, 1)], hprime := hprime_1222, heq := rfl },
  { C := 125067215, D := 65691648, P := 183917794301, Q := 175076294400, lo := 1609938, hi := 3219874, k := 14287569400685, N0 := 529096303816416200043604379778743815315, pe := [(5, 1), (7, 1), (23, 1), (8017, 1), (328061, 1), (249903511877656802954623859, 1)], hprime := hprime_1223, heq := rfl },
  { C := 125067215, D := 65691648, P := 183904155733, Q := 175063311360, lo := 1611722, hi := 3223441, k := 14270698448965, N0 := 529017835261159363078293955389529954235, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (2322137854228911015860649893069069, 1)], hprime := hprime_1224, heq := rfl },
  { C := 125067215, D := 65691648, P := 126478312859, Q := 120398107200, lo := 1612644, hi := 3225286, k := 9808923513515, N0 := 250218464667892507627189893334938758485, pe := [(5, 1), (7, 1), (17, 1), (41, 1), (21939817, 1), (256012302841, 1), (1826100584881919, 1)], hprime := hprime_1225, heq := rfl },
  { C := 125067215, D := 65691648, P := 183893926807, Q := 175053574080, lo := 1613063, hi := 3226123, k := 14258045235175, N0 := 528958987663527274242707292698961203225, pe := [(5, 2), (7, 1), (23, 1), (12919, 1), (10172488739701643623604259366631, 1)], hprime := hprime_1226, heq := rfl },
  { C := 125067215, D := 65691648, P := 9670088497, Q := 9205217280, lo := 1613584, hi := 3227165, k := 749519229025, N0 := 1462675963192546788384980470441193375, pe := [(5, 3), (7, 1), (19, 1), (211, 1), (52249, 1), (36781094971, 1), (216970843999111, 1)], hprime := hprime_1227, heq := rfl },
  { C := 125067215, D := 65691648, P := 121469372461, Q := 115629897600, lo := 16138600, hi := 32277197, k := 941335523485, N0 := 230791899042974222976097058999524380515, pe := [(5, 1), (7, 1), (31, 1), (6011, 1), (7559, 1), (47591, 1), (23902783, 1), (4115346903530147, 1)], hprime := hprime_1228, heq := rfl },
  { C := 125067215, D := 65691648, P := 183876878597, Q := 175037345280, lo := 1615302, hi := 3230602, k := 14236956545525, N0 := 528860915608065295494626960788664036875, pe := [(5, 4), (7, 1), (23, 1), (17519, 1), (595461787, 1), (503816480955936659023, 1)], hprime := hprime_1229, heq := rfl },
  { C := 125067215, D := 65691648, P := 126468041621, Q := 120388329600, lo := 1615508, hi := 3231013, k := 9790739806085, N0 := 250177825820335116753530021340064417915, pe := [(5, 1), (7, 1), (23, 1), (435221, 1), (714073787458206224245607500643, 1)], hprime := hprime_1230, heq := rfl },
  { C := 125067215, D := 65691648, P := 86696126183, Q := 82528373760, lo := 1617102, hi := 3234202, k := 6705112322615, N0 := 117567318174392649790263454268608048585, pe := [(5, 1), (7, 1), (109, 1), (137, 1), (3342509, 1), (7723927, 1), (8712860412617350949, 1)], hprime := hprime_1231, heq := rfl },
  { C := 125067215, D := 65691648, P := 183853011103, Q := 175014624960, lo := 1618449, hi := 3236895, k := 14207432380015, N0 := 528723630005660680800899118519614583185, pe := [(5, 1), (7, 1), (23, 1), (1696838650489, 1), (387072477510118164486053, 1)], hprime := hprime_1232, heq := rfl },
  { C := 125067215, D := 65691648, P := 183846191819, Q := 175008133440, lo := 1619350, hi := 3238698, k := 14198996904155, N0 := 528684408821096967078459296958179006245, pe := [(5, 1), (7, 1), (23, 1), (656750818411300580221688567649911809, 1)], hprime := hprime_1233, heq := rfl },
  { C := 125067215, D := 65691648, P := 183842782177, Q := 175004887680, lo := 1619802, hi := 3239600, k := 14194779166225, N0 := 528664798774359472915581694120510024175, pe := [(5, 2), (7, 1), (23, 1), (560489, 1), (234340534106751203428666063823, 1)], hprime := hprime_1234, heq := rfl },
  { C := 125067215, D := 65691648, P := 173450193361, Q := 165111811200, lo := 16199469, hi := 32398934, k := 1339113955585, N0 := 470583354916534386092717294409137692415, pe := [(5, 1), (7, 1), (23, 1), (571, 1), (3326119, 1), (30624107, 1), (10050863071101770221, 1)], hprime := hprime_1235, heq := rfl },
  { C := 125067215, D := 65691648, P := 12893226167, Q := 12273408672, lo := 1619956, hi := 3239909, k := 995410528007, N0 := 2600221997771452449047791202992175353, pe := [(7, 1), (17, 1), (23, 1), (950026305360413755589255097914569, 1)], hprime := hprime_1236, heq := rfl },
  { C := 125067215, D := 65691648, P := 126450922891, Q := 120372033600, lo := 1620305, hi := 3240607, k := 9760433627035, N0 := 250110101741997287361895327140518436965, pe := [(5, 1), (7, 1), (13, 1), (315995814553, 1), (1739556367474913031738091, 1)], hprime := hprime_1237, heq := rfl },
  { C := 125067215, D := 65691648, P := 66342083149, Q := 63152812800, lo := 1620365, hi := 3240727, k := 5120591128765, N0 := 68843895191370517954863212854901479235, pe := [(5, 1), (7, 1), (1011457982393, 1), (1944686253190195258501097, 1)], hprime := hprime_1238, heq := rfl },
  { C := 125067215, D := 65691648, P := 86689236379, Q := 82521815040, lo := 1621242, hi := 3242481, k := 6687459357355, N0 := 117548632411267896160017799336156745045, pe := [(5, 1), (7, 2), (1709, 1), (280743321458468124717922640847749, 1)], hprime := hprime_1239, heq := rfl },
  { C := 125067215, D := 65691648, P := 183825733967, Q := 174988658880, lo := 1622061, hi := 3244119, k := 14173690476575, N0 := 528566753996115629084616759362653177825, pe := [(5, 2), (7, 1), (23, 1), (311, 1), (6183714727, 1), (119756530121, 1), (570196988609, 1)], hprime := hprime_1240, heq := rfl },
  { C := 125067215, D := 65691648, P := 126437227907, Q := 120358996800, lo := 1624164, hi := 3248325, k := 9736188683795, N0 := 250055929080159063706606154993601780205, pe := [(5, 1), (7, 1), (61, 1), (6780346553, 1), (17273780050964251506578611, 1)], hprime := hprime_1241, heq := rfl },
  { C := 125067215, D := 65691648, P := 10453508707, Q := 9950976000, lo := 1625434, hi := 3250866, k := 804334154995, N0 := 1709272856229859636016438274086325005, pe := [(5, 1), (7, 2), (59, 1), (1465081, 1), (105566897, 1), (764546505290252323, 1)], hprime := hprime_1242, heq := rfl },
  { C := 125067215, D := 65691648, P := 1032211039, Q := 982589440, lo := 1627902, hi := 3255801, k := 79302007855, N0 := 16665725472035562334051386546414545, pe := [(5, 1), (7, 1), (23, 1), (1181, 1), (14423, 1), (1215410103073259543073863, 1)], hprime := hprime_1243, heq := rfl },
  { C := 125067215, D := 65691648, P := 6784064549, Q := 6457933440, lo := 1627993, hi := 3255984, k := 521172157205, N0 := 719891702499214828724648838558121195, pe := [(5, 1), (7, 1), (10837, 1), (790229899, 1), (16857186839, 1), (142479207961, 1)], hprime := hprime_1244, heq := rfl },
  { C := 125067215, D := 65691648, P := 126420109177, Q := 120342700800, lo := 1629015, hi := 3258026, k := 9705882504745, N0 := 249988221503901333960017918825856119255, pe := [(5, 1), (7, 1), (17, 1), (2381, 1), (176458744827857325648793790354209, 1)], hprime := hprime_1245, heq := rfl },
  { C := 125067215, D := 65691648, P := 10452943973, Q := 9950438400, lo := 1629299, hi := 3258596, k := 802382821205, N0 := 1709088177288672004008680182553626795, pe := [(5, 1), (7, 1), (47, 1), (11071, 1), (93845124947248308253452237001, 1)], hprime := hprime_1246, heq := rfl },
  { C := 125067215, D := 65691648, P := 86675456771, Q := 82508697600, lo := 1629588, hi := 3259173, k := 6652153426835, N0 := 117511265340153098410530015123878317165, pe := [(5, 1), (7, 1), (17, 1), (37, 1), (47, 1), (327179, 1), (42670007, 1), (8134948730218328321, 1)], hprime := hprime_1247, heq := rfl },
  { C := 125067215, D := 65691648, P := 28928991191, Q := 27538284480, lo := 1629652, hi := 3259301, k := 2220150143015, N0 := 13090426697653764499027311964743092185, pe := [(5, 1), (7, 1), (461, 1), (811306271933917849335439229299231, 1)], hprime := hprime_1248, heq := rfl },
  { C := 125067215, D := 65691648, P := 15154728607, Q := 14426193600, lo := 1629796, hi := 3259590, k := 1162943786095, N0 := 3592390600213596984275357044105941905, pe := [(5, 1), (7, 2), (13, 1), (1127909136644771423634335021697313, 1)], hprime := hprime_1249, heq := rfl },
  { C := 125067215, D := 65691648, P := 126416685431, Q := 120339441600, lo := 1629989, hi := 3259974, k := 9699821268935, N0 := 249974681088788461320370035461093675065, pe := [(5, 1), (7, 1), (2001509, 1), (9735143306143, 1), (366545660592310057, 1)], hprime := hprime_1250, heq := rfl },
  { C := 125067215, D := 65691648, P := 173443374077, Q := 165105319680, lo := 16301520, hi := 32603037, k := 1330678479725, N0 := 470546353006438129226786185170246550675, pe := [(5, 2), (7, 1), (23, 1), (219154499, 1), (533440685663403421324361593, 1)], hprime := hprime_1251, heq := rfl },
  { C := 125067215, D := 65691648, P := 183764360411, Q := 174930235200, lo := 1630252, hi := 3260501, k := 14097771193835, N0 := 528213868079559843664381490375103814165, pe := [(5, 1), (7, 1), (23, 1), (28510789, 1), (23014666333892268536461300477, 1)], hprime := hprime_1252, heq := rfl },
  { C := 125067215, D := 65691648, P := 28114559237, Q := 26763004800, lo := 1630319, hi := 3260635, k := 2156763705845, N0 := 12363737708635802071669900234876358155, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (4075429, 1), (7955439599, 1), (33731969751218201, 1)], hprime := hprime_1253, heq := rfl },
  { C := 125067215, D := 65691648, P := 10243427659, Q := 9750988800, lo := 16332866, hi := 32665729, k := 78437985115, N0 := 1641260789683451538427007324070302885, pe := [(5, 1), (7, 1), (46893165419527186812200209259151511, 1)], hprime := hprime_1254, heq := rfl },
  { C := 125067215, D := 65691648, P := 183740492917, Q := 174907514880, lo := 1633461, hi := 3266919, k := 14068247028325, N0 := 528076666490987084515369071335570546075, pe := [(5, 2), (7, 1), (23, 1), (131199171799003002364066850021259763, 1)], hprime := hprime_1255, heq := rfl },
  { C := 125067215, D := 65691648, P := 183733673633, Q := 174901023360, lo := 1634380, hi := 3268758, k := 14059811552465, N0 := 528037469310375329519990799268282450735, pe := [(5, 1), (7, 1), (23, 1), (739, 1), (51428238791, 1), (17259283816552006132823, 1)], hprime := hprime_1256, heq := rfl },
  { C := 125067215, D := 65691648, P := 66328218917, Q := 63139614720, lo := 1634830, hi := 3269657, k := 5074224210965, N0 := 68815123696085923821561376055694662635, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (3929, 1), (26838585277117, 1), (62359555938925823, 1)], hprime := hprime_1257, heq := rfl },
  { C := 125067215, D := 65691648, P := 183713215781, Q := 174881548800, lo := 1637145, hi := 3274287, k := 14034505124885, N0 := 527919886497249867707332910155199067115, pe := [(5, 1), (7, 1), (23, 1), (655801101238819711437680633733166543, 1)], hprime := hprime_1258, heq := rfl },
  { C := 125067215, D := 65691648, P := 64959126007, Q := 61836304320, lo := 16396375, hi := 32792748, k := 495491078215, N0 := 66003555478683113727669381485494675385, pe := [(5, 1), (7, 1), (643, 1), (2932839612472033491564958075338577, 1)], hprime := hprime_1259, heq := rfl },
  { C := 125067215, D := 65691648, P := 86658232261, Q := 82492300800, lo := 1640145, hi := 3280287, k := 6608021013685, N0 := 117464564854637181556801895457200618315, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (21467, 1), (46855759287361, 1), (5968877772654773, 1)], hprime := hprime_1260, heq := rfl },
  { C := 125067215, D := 65691648, P := 183689348287, Q := 174858828480, lo := 1640383, hi := 3280764, k := 14004980959375, N0 := 527782723096782497442282047129082247025, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (6599699, 1), (1168735497360372381549859987, 1)], hprime := hprime_1261, heq := rfl },
  { C := 125067215, D := 65691648, P := 10451249771, Q := 9948825600, lo := 1641008, hi := 3282012, k := 796528819835, N0 := 1708534200329431809577380221415244165, pe := [(5, 1), (7, 1), (19, 1), (51109, 1), (175419506369, 1), (286567386647083081, 1)], hprime := hprime_1262, heq := rfl },
  { C := 125067215, D := 65691648, P := 126375600479, Q := 120300331200, lo := 1641770, hi := 3283536, k := 9627086439215, N0 := 249812224711039495696009295672398232785, pe := [(5, 1), (7, 1), (66933942659, 1), (106634867916919497901490089, 1)], hprime := hprime_1263, heq := rfl },
  { C := 125067215, D := 65691648, P := 183679119361, Q := 174849091200, lo := 1641775, hi := 3283547, k := 13992327745585, N0 := 527723944237740108597826185262663102415, pe := [(5, 1), (7, 1), (23, 1), (359, 1), (1826066001964532634121096161742117, 1)], hprime := hprime_1264, heq := rfl },
  { C := 125067215, D := 65691648, P := 12890328053, Q := 12270649776, lo := 1642366, hi := 3284729, k := 981607459301, N0 := 2599053161690837319074340304065582619, pe := [(7, 1), (17, 1), (23, 1), (235265507, 1), (135931833421, 1), (29693468606621, 1)], hprime := hprime_1265, heq := rfl },
  { C := 125067215, D := 65691648, P := 20504153669, Q := 19518455040, lo := 1643141, hi := 3286279, k := 1560669150005, N0 := 6576138003268422188747067564259976395, pe := [(5, 1), (7, 1), (23, 1), (947, 1), (1439, 1), (20679587, 1), (289882771026392855609, 1)], hprime := hprime_1266, heq := rfl },
  { C := 125067215, D := 65691648, P := 126368752987, Q := 120293812800, lo := 1643751, hi := 3287498, k := 9614963967595, N0 := 249785153782061810203741403761953536405, pe := [(5, 1), (7, 1), (2441, 1), (2923686472547103765479503760308463, 1)], hprime := hprime_1267, heq := rfl },
  { C := 125067215, D := 65691648, P := 121459101223, Q := 115620120000, lo := 16455097, hi := 32910192, k := 923151816055, N0 := 230752869698295884149301727039574583945, pe := [(5, 1), (7, 1), (43, 1), (1270279, 1), (120701173452831196585665309391, 1)], hprime := hprime_1268, heq := rfl },
  { C := 125067215, D := 65691648, P := 183641613299, Q := 174813387840, lo := 1646901, hi := 3293798, k := 13945932628355, N0 := 527508449759195301349726499495631634045, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (67, 1), (38561, 1), (131611, 1), (148243243434890232644909, 1)], hprime := hprime_1269, heq := rfl },
  { C := 125067215, D := 65691648, P := 183638203657, Q := 174810142080, lo := 1647368, hi := 3294734, k := 13941714890425, N0 := 527488861534232315120541214379914907975, pe := [(5, 2), (7, 1), (23, 1), (131053133300430388849823904193767679, 1)], hprime := hprime_1270, heq := rfl },
  { C := 125067215, D := 65691648, P := 43473466163, Q := 41383560960, lo := 1647740, hi := 3295476, k := 3299738578115, N0 := 29562132412792441652106605229846369085, pe := [(5, 1), (7, 2), (887, 1), (136033556877309167117348573406559, 1)], hprime := hprime_1271, heq := rfl },
  { C := 125067215, D := 65691648, P := 6547462897, Q := 6232705920, lo := 1647883, hi := 3295763, k := 496924690465, N0 := 670553314903781965404358577693063135, pe := [(5, 1), (7, 1), (17, 1), (214733, 1), (5248286761619438244761482201, 1)], hprime := hprime_1272, heq := rfl },
  { C := 125067215, D := 65691648, P := 7500434917, Q := 7139865600, lo := 1648127, hi := 3296250, k := 569167071445, N0 := 879954295262513814726739687060256555, pe := [(5, 1), (7, 1), (19, 1), (10406975212511, 1), (127149293116156966397, 1)], hprime := hprime_1273, heq := rfl },
  { C := 125067215, D := 65691648, P := 183631384373, Q := 174803650560, lo := 1648304, hi := 3296606, k := 13933279414565, N0 := 527449686175395068058855260034579068635, pe := [(5, 1), (7, 1), (17, 1), (23, 2), (570217, 1), (2938787876901900665866762081, 1)], hprime := hprime_1274, heq := rfl },
  { C := 125067215, D := 65691648, P := 24147012361, Q := 22986190080, lo := 1651509, hi := 3303015, k := 1828632059065, N0 := 9120403025295734754741193866509624135, pe := [(5, 1), (7, 1), (43, 1), (113, 1), (773, 1), (69377651207752843871097257323, 1)], hprime := hprime_1275, heq := rfl },
  { C := 125067215, D := 65691648, P := 183607516879, Q := 174780930240, lo := 1651590, hi := 3303177, k := 13903755249055, N0 := 527312583875896320008142886629928565345, pe := [(5, 1), (7, 1), (23, 1), (745933, 1), (46261651, 1), (16717045019, 1), (1135512173377, 1)], hprime := hprime_1276, heq := rfl },
  { C := 125067215, D := 65691648, P := 183597287953, Q := 174771192960, lo := 1653002, hi := 3306001, k := 13891102035265, N0 := 527253831202983340684117806029852127935, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 1), (199, 1), (946131038420641, 1), (14083887395049779, 1)], hprime := hprime_1277, heq := rfl },
  { C := 125067215, D := 65691648, P := 183587059027, Q := 174761455680, lo := 1654417, hi := 3308831, k := 13878448821475, N0 := 527195081803336537550146573088068528925, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (79, 1), (4292907097, 1), (7287037668184696275383, 1)], hprime := hprime_1278, heq := rfl },
  { C := 125067215, D := 65691648, P := 12613335899, Q := 12006973440, lo := 1655691, hi := 3311379, k := 952784206955, N0 := 2488554424368214948994056086884631445, pe := [(5, 1), (7, 1), (12996251, 1), (2171357203, 1), (2519589180061318759, 1)], hprime := hprime_1279, heq := rfl },
  { C := 125067215, D := 65691648, P := 121455677477, Q := 115616860800, lo := 16563385, hi := 33126768, k := 917090580245, N0 := 230739860650162220080149792298782443755, pe := [(5, 1), (7, 1), (20686629672607, 1), (318687362392207123052999, 1)], hprime := hprime_1280, heq := rfl },
  { C := 125067215, D := 65691648, P := 22609376651, Q := 21522473280, lo := 1656556, hi := 3313109, k := 1706971733915, N0 := 7995845576459303746126265511502045285, pe := [(5, 1), (7, 2), (17, 1), (743, 1), (11621, 1), (84211, 1), (2640269462805804774313, 1)], hprime := hprime_1281, heq := rfl },
  { C := 125067215, D := 65691648, P := 66307422569, Q := 63119817600, lo := 1657030, hi := 3314056, k := 5004673834265, N0 := 68771977728286833463169357276167381735, pe := [(5, 1), (7, 1), (531837421, 1), (3694575770326668708092675201, 1)], hprime := hprime_1282, heq := rfl },
  { C := 125067215, D := 65691648, P := 12888395977, Q := 12268810512, lo := 1657660, hi := 3315316, k := 972405413497, N0 := 2598274083616609016164293269030889863, pe := [(7, 1), (17, 1), (23, 1), (109903, 1), (2576149369, 1), (3352969293533393057, 1)], hprime := hprime_1283, heq := rfl },
  { C := 125067215, D := 65691648, P := 183559781891, Q := 174735489600, lo := 1658203, hi := 3316403, k := 13844706918035, N0 := 527038432740246368344264318239410585965, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (45751, 1), (13363963, 1), (3349909501, 1), (8639244225373, 1)], hprime := hprime_1284, heq := rfl },
  { C := 125067215, D := 65691648, P := 10448426101, Q := 9946137600, lo := 1660909, hi := 3321814, k := 786772150885, N0 := 1707611104945107157498461331050313115, pe := [(5, 1), (7, 1), (48788888712717347357098895172866089, 1)], hprime := hprime_1285, heq := rfl },
  { C := 125067215, D := 65691648, P := 86623783241, Q := 82459507200, lo := 1661689, hi := 3323374, k := 6519756187385, N0 := 117371191728197282293117691452746340615, pe := [(5, 1), (7, 1), (83, 1), (40403164106092007674050840431237983, 1)], hprime := hprime_1286, heq := rfl },
  { C := 125067215, D := 65691648, P := 126307125559, Q := 120235147200, lo := 1661806, hi := 3323608, k := 9505861723015, N0 := 249541581429583039353516208695152548985, pe := [(5, 1), (7, 1), (4538384047, 1), (169491565273, 1), (9268843390919941, 1)], hprime := hprime_1287, heq := rfl },
  { C := 125067215, D := 65691648, P := 183518866187, Q := 174696540480, lo := 1663916, hi := 3327829, k := 13794094062875, N0 := 526803502789160130402825571410328183525, pe := [(5, 2), (7, 1), (23, 1), (691, 1), (10267, 1), (5145403, 1), (3585434264128255351991, 1)], hprime := hprime_1288, heq := rfl },
  { C := 125067215, D := 65691648, P := 24714627841, Q := 23526518400, lo := 1664543, hi := 3329084, k := 1856961313585, N0 := 9554222903604902141994147172910302415, pe := [(5, 1), (7, 2), (2543, 1), (556069, 1), (25794285457, 1), (1069130547625193, 1)], hprime := hprime_1289, heq := rfl },
  { C := 125067215, D := 65691648, P := 183508637261, Q := 174686803200, lo := 1665351, hi := 3330699, k := 13781440849085, N0 := 526744778484554011392600503848789678915, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (978151659239, 1), (51458226068278257510629, 1)], hprime := hprime_1290, heq := rfl },
  { C := 125067215, D := 65691648, P := 12887429939, Q := 12267890880, lo := 1665415, hi := 3330828, k := 967804390595, N0 := 2597884588373349399830945820788454205, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (2789, 1), (68065421383719075915336421237, 1)], hprime := hprime_1291, heq := rfl },
  { C := 125067215, D := 65691648, P := 86616893437, Q := 82452948480, lo := 1666068, hi := 3332132, k := 6502103222125, N0 := 117352521558044011951384376304479664275, pe := [(5, 2), (7, 2), (17, 1), (577, 1), (3491, 1), (38449, 1), (2673691123, 1), (27213567014483, 1)], hprime := hprime_1292, heq := rfl },
  { C := 125067215, D := 65691648, P := 173419506583, Q := 165082599360, lo := 16669119, hi := 33338236, k := 1301154314215, N0 := 470416857777532846861215769638152488985, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (199, 1), (30113, 1), (136309001, 1), (24669330476473062199, 1)], hprime := hprime_1293, heq := rfl },
  { C := 125067215, D := 65691648, P := 126286583083, Q := 120215592000, lo := 1667916, hi := 3335830, k := 9469494308155, N0 := 249460417048751608502182143190432731845, pe := [(5, 1), (7, 1), (238837637, 1), (29842199816719794520275132491, 1)], hprime := hprime_1294, heq := rfl },
  { C := 125067215, D := 65691648, P := 7851991393, Q := 7474521600, lo := 1669818, hi := 3339632, k := 588104713105, N0 := 964377008653997656174342434864118895, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (67, 1), (431, 1), (3389, 1), (8695051, 1), (8330450490654377, 1)], hprime := hprime_1295, heq := rfl },
  { C := 125067215, D := 65691648, P := 183474540841, Q := 174654345600, lo := 1670153, hi := 3340303, k := 13739263469785, N0 := 526549054442789331620016956175776274215, pe := [(5, 1), (7, 1), (23, 2), (28439052359858997116933132928748381, 1)], hprime := hprime_1296, heq := rfl },
  { C := 125067215, D := 65691648, P := 20135605571, Q := 19167624000, lo := 1671621, hi := 3343240, k := 1506505249235, N0 := 6341859389838923988450030827769310765, pe := [(5, 1), (7, 1), (181195982566826399670000880793408879, 1)], hprime := hprime_1297, heq := rfl },
  { C := 125067215, D := 65691648, P := 183454082989, Q := 174634871040, lo := 1673048, hi := 3346093, k := 13713957042205, N0 := 526431637475150130103420681749530036195, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (11083938045586906623927164580472261, 1)], hprime := hprime_1298, heq := rfl },
  { C := 125067215, D := 65691648, P := 11160158467, Q := 10623654720, lo := 1673079, hi := 3346154, k := 834253197715, N0 := 1948174885440257531405903955093515885, pe := [(5, 1), (7, 1), (521, 1), (3181, 1), (2148266881, 1), (15634005863731983731, 1)], hprime := hprime_1299, heq := rfl },
  { C := 125067215, D := 65691648, P := 10446731899, Q := 9944524800, lo := 1673088, hi := 3346173, k := 780918149515, N0 := 1707057367443157769435058623750778485, pe := [(5, 1), (7, 1), (250961068942289, 1), (194345154197796839639, 1)], hprime := hprime_1300, heq := rfl },
  { C := 125067215, D := 65691648, P := 183443854063, Q := 174625133760, lo := 1674500, hi := 3348997, k := 13701303828415, N0 := 526372933901229793630203316023846174785, pe := [(5, 1), (7, 1), (23, 1), (20040689, 1), (32627591845535675636019276733, 1)], hprime := hprime_1301, heq := rfl },
  { C := 125067215, D := 65691648, P := 50843317433, Q := 48399120000, lo := 1674968, hi := 3349933, k := 3796393260905, N0 := 40434769978211726474200365463741139095, pe := [(5, 1), (7, 1), (208673, 1), (5536313477232899112035216475229, 1)], hprime := hprime_1302, heq := rfl },
  { C := 125067215, D := 65691648, P := 126262616861, Q := 120192777600, lo := 1675105, hi := 3350208, k := 9427065657485, N0 := 249365741956551484372283818778191046515, pe := [(5, 1), (7, 1), (337, 1), (21141648321878040218082561998998817, 1)], hprime := hprime_1303, heq := rfl },
  { C := 125067215, D := 65691648, P := 183437034779, Q := 174618642240, lo := 1675469, hi := 3350935, k := 13692868352555, N0 := 526333800003764111642532765350219621845, pe := [(5, 1), (7, 1), (23, 1), (12343, 1), (2645101, 1), (911920549, 1), (21960660052476247, 1)], hprime := hprime_1304, heq := rfl },
  { C := 125067215, D := 65691648, P := 173412687299, Q := 165076107840, lo := 16777232, hi := 33554461, k := 1292718838355, N0 := 470379862413968942375392355715847024045, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (359, 1), (961313, 1), (19024075890669942577049063, 1)], hprime := hprime_1305, heq := rfl },
  { C := 125067215, D := 65691648, P := 126252345623, Q := 120183000000, lo := 1678206, hi := 3356409, k := 9408881950055, N0 := 249325172417730512007819070516878049945, pe := [(5, 1), (7, 1), (109, 1), (317, 1), (206163758712479389433060656727659, 1)], hprime := hprime_1306, heq := rfl },
  { C := 125067215, D := 65691648, P := 18520246243, Q := 17629920000, lo := 1679570, hi := 3359136, k := 1379090096755, N0 := 5365135936258315456158784445268303245, pe := [(5, 1), (7, 1), (153289598178809013033108127007665807, 1)], hprime := hprime_1307, heq := rfl },
  { C := 125067215, D := 65691648, P := 183406348001, Q := 174589430400, lo := 1679846, hi := 3359689, k := 13654908711185, N0 := 526157715468132511743311449439510744815, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (53, 1), (809, 1), (8628077, 1), (60923333942644058186263, 1)], hprime := hprime_1308, heq := rfl },
  { C := 125067215, D := 65691648, P := 86592779123, Q := 82429992960, lo := 1681583, hi := 3363162, k := 6440317843715, N0 := 117287187657236178221702028123684767485, pe := [(5, 1), (7, 2), (2671, 1), (179229956917819020960890636578343, 1)], hprime := hprime_1309, heq := rfl },
  { C := 125067215, D := 65691648, P := 15509271433, Q := 14763692160, lo := 1683323, hi := 3366643, k := 1152305790265, N0 := 3762443697341124245397055887403188935, pe := [(5, 1), (7, 1), (17, 1), (6323434785447267639322783004038973, 1)], hprime := hprime_1310, heq := rfl },
  { C := 125067215, D := 65691648, P := 183375661223, Q := 174560218560, lo := 1684247, hi := 3368491, k := 13616949069815, N0 := 525981660391896497554574762453437413385, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (1021, 1), (67914528691, 1), (55757023743428815723, 1)], hprime := hprime_1311, heq := rfl },
  { C := 125067215, D := 65691648, P := 31719707359, Q := 30194841600, lo := 1686978, hi := 3373953, k := 2351600778415, N0 := 15737855717818126932887945161829237585, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (467, 1), (4676767, 1), (232111277719, 1), (1042291266091, 1)], hprime := hprime_1312, heq := rfl },
  { C := 125067215, D := 65691648, P := 126211260671, Q := 120143889600, lo := 1690730, hi := 3381457, k := 9336147120335, N0 := 249162927266606821840052993535226703665, pe := [(5, 1), (7, 1), (31, 1), (61283, 1), (12860132751769, 1), (291385688426841487, 1)], hprime := hprime_1313, heq := rfl },
  { C := 125067215, D := 65691648, P := 86575554613, Q := 82413596160, lo := 1692849, hi := 3385694, k := 6396185430565, N0 := 117240531723067356478009164983248860635, pe := [(5, 1), (7, 1), (101, 1), (33165638394078460106933285709547061, 1)], hprime := hprime_1314, heq := rfl },
  { C := 125067215, D := 65691648, P := 28918212209, Q := 27528023040, lo := 1693539, hi := 3387076, k := 2135600511905, N0 := 13080673190151925918872645364594918495, pe := [(5, 1), (7, 1), (1697, 1), (115021, 1), (24115103, 1), (79398801760700340887, 1)], hprime := hprime_1315, heq := rfl },
  { C := 125067215, D := 65691648, P := 126200989433, Q := 120134112000, lo := 1693892, hi := 3387780, k := 9317963412905, N0 := 249122374229865949120634703305714027095, pe := [(5, 1), (7, 1), (19, 1), (3671, 1), (306517, 1), (184092547, 1), (1808489250559895767, 1)], hprime := hprime_1316, heq := rfl },
  { C := 125067215, D := 65691648, P := 86572109711, Q := 82410316800, lo := 1695120, hi := 3390238, k := 6387358947935, N0 := 117231201650017269507021473768317724065, pe := [(5, 1), (7, 1), (3349462904286207700200613536237649259, 1)], hprime := hprime_1317, heq := rfl },
  { C := 125067215, D := 65691648, P := 183283600889, Q := 174472583040, lo := 1697598, hi := 3395194, k := 13503070145705, N0 := 525453671919561969251272475043030692695, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (199, 1), (653, 1), (6420833, 1), (46018451141489176715297, 1)], hprime := hprime_1318, heq := rfl },
  { C := 125067215, D := 65691648, P := 183280191247, Q := 174469337280, lo := 1698097, hi := 3396191, k := 13498852407775, N0 := 525434121882704371906048745940730414625, pe := [(5, 3), (7, 1), (23, 1), (89, 1), (1721, 1), (25783183, 1), (953176039, 1), (6935884605149, 1)], hprime := hprime_1319, heq := rfl },
  { C := 125067215, D := 65691648, P := 66269295931, Q := 63083522880, lo := 1699373, hi := 3398744, k := 4877164810315, N0 := 68692911928136813762314951353799208885, pe := [(5, 1), (7, 1), (881779, 1), (5225971816733, 1), (425909245232039873, 1)], hprime := hprime_1320, heq := rfl },
  { C := 125067215, D := 65691648, P := 126180446957, Q := 120114556800, lo := 1700252, hi := 3400501, k := 9281595998045, N0 := 249041278057632263468825997665768865955, pe := [(5, 1), (7, 1), (113, 1), (1967952629, 1), (31997069776655073544865069, 1)], hprime := hprime_1321, heq := rfl },
  { C := 125067215, D := 65691648, P := 7849926619, Q := 7472556000, lo := 1702593, hi := 3405183, k := 576631879915, N0 := 963869875548130319443276050353080085, pe := [(5, 1), (7, 1), (13, 1), (12589, 1), (578635568417, 1), (290810880283371599, 1)], hprime := hprime_1322, heq := rfl },
  { C := 125067215, D := 65691648, P := 33953234429, Q := 32320995840, lo := 1703220, hi := 3406436, k := 2493184343405, N0 := 18032233283248743125828388989398286995, pe := [(5, 1), (7, 1), (29, 1), (402443, 1), (407985925117, 1), (108201658175825243, 1)], hprime := hprime_1323, heq := rfl },
  { C := 125067215, D := 65691648, P := 66265829873, Q := 63080223360, lo := 1703333, hi := 3406663, k := 4865573080865, N0 := 68685726383148735776003970826531418335, pe := [(5, 1), (7, 1), (1843594607, 1), (1064469009499994172076433083, 1)], hprime := hprime_1324, heq := rfl },
  { C := 125067215, D := 65691648, P := 9423095723, Q := 8970097920, lo := 1704498, hi := 3408994, k := 691418322875, N0 := 1388911003707449556392219131785619525, pe := [(5, 2), (7, 1), (26053, 1), (304634180589556356304943029711, 1)], hprime := hprime_1325, heq := rfl },
  { C := 125067215, D := 65691648, P := 126163328227, Q := 120098260800, lo := 1705590, hi := 3411178, k := 9251289818995, N0 := 248973707998708697430958245096359205005, pe := [(5, 1), (7, 1), (997, 1), (39409, 1), (185022989391511, 1), (978518805217381, 1)], hprime := hprime_1326, heq := rfl },
  { C := 125067215, D := 65691648, P := 183222227333, Q := 174414159360, lo := 1706625, hi := 3413247, k := 13427150862965, N0 := 525101826901650212268160761392603940235, pe := [(5, 1), (7, 1), (23, 1), (857671, 1), (99173953517, 1), (7668833285576231261, 1)], hprime := hprime_1327, heq := rfl },
  { C := 125067215, D := 65691648, P := 183211998407, Q := 174404422080, lo := 1708140, hi := 3416276, k := 13414497649175, N0 := 525043197521763202769497275921557749225, pe := [(5, 2), (7, 1), (23, 1), (130445514912239305035899944328337329, 1)], hprime := hprime_1328, heq := rfl },
  { C := 125067215, D := 65691648, P := 14994910033, Q := 14274057600, lo := 1708334, hi := 3416665, k := 1097778981505, N0 := 3517020835618382869403558251149530495, pe := [(5, 1), (23, 1), (53, 1), (594037, 1), (347603611, 1), (2794495764482478103, 1)], hprime := hprime_1329, heq := rfl },
  { C := 125067215, D := 65691648, P := 126153056989, Q := 120088483200, lo := 1708810, hi := 3417617, k := 9233106111565, N0 := 248933170363909251046916649029860160435, pe := [(5, 1), (7, 1), (23, 1), (309233752004856212480641800037093367, 1)], hprime := hprime_1330, heq := rfl },
  { C := 125067215, D := 65691648, P := 10441649293, Q := 9939686400, lo := 1710747, hi := 3421491, k := 763356145405, N0 := 1705396693716213919572619322989582595, pe := [(5, 1), (7, 2), (4027, 1), (5144656393, 1), (335986114006999466221, 1)], hprime := hprime_1331, heq := rfl },
  { C := 125067215, D := 65691648, P := 183188130913, Q := 174381701760, lo := 1711684, hi := 3423366, k := 13384973483665, N0 := 524906408364728643567269661826922119535, pe := [(5, 1), (7, 1), (23, 1), (227, 1), (677, 1), (1719248779, 1), (12458218417, 1), (198096500471, 1)], hprime := hprime_1332, heq := rfl },
  { C := 125067215, D := 65691648, P := 183181311629, Q := 174375210240, lo := 1712700, hi := 3425397, k := 13376538007805, N0 := 524867329021699231413829905458176206595, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (4071034619, 1), (7922419669, 1), (546373083607997, 1)], hprime := hprime_1333, heq := rfl },
  { C := 125067215, D := 65691648, P := 12881633711, Q := 12262373088, lo := 1713544, hi := 3427086, k := 940198253183, N0 := 2595548230027755193534326101182590337, pe := [(7, 1), (17, 1), (23, 1), (41, 1), (40559, 1), (146041321, 1), (3904877891911869199, 1)], hprime := hprime_1334, heq := rfl },
  { C := 125067215, D := 65691648, P := 183167673061, Q := 174362227200, lo := 1714735, hi := 3429467, k := 13359667056085, N0 := 524789174699995308693688856265074831915, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (47, 1), (659, 1), (37117, 1), (375017, 1), (1996793, 1), (44545098732679, 1)], hprime := hprime_1335, heq := rfl },
  { C := 125067215, D := 65691648, P := 84319143803, Q := 80265615360, lo := 17151736, hi := 34303469, k := 614839307915, N0 := 111208852460906775005249911479172903285, pe := [(5, 1), (7, 1), (3177395784597336428721426042262082951, 1)], hprime := hprime_1336, heq := rfl },
  { C := 125067215, D := 65691648, P := 126132514513, Q := 120068928000, lo := 1715288, hi := 3430573, k := 9196738696705, N0 := 248852104995558418065861331715942263295, pe := [(5, 1), (7, 1), (13901, 1), (87683, 1), (5833266667204679518981107139, 1)], hprime := hprime_1337, heq := rfl },
  { C := 125067215, D := 65691648, P := 66255431699, Q := 63070324800, lo := 1715325, hi := 3430647, k := 4830797892515, N0 := 68664172003210061985383176528584635485, pe := [(5, 1), (7, 1), (193, 1), (784546591, 1), (1931496949, 1), (6707984770636733, 1)], hprime := hprime_1338, heq := rfl },
  { C := 125067215, D := 65691648, P := 126129090767, Q := 120065668800, lo := 1716373, hi := 3432742, k := 9190677460895, N0 := 248838595384328398096966836677207083105, pe := [(5, 1), (7, 1), (17, 1), (204509, 1), (2272988017, 1), (899686500740694222503, 1)], hprime := hprime_1339, heq := rfl },
  { C := 125067215, D := 65691648, P := 168558497, Q := 160455360, lo := 1717645, hi := 3435288, k := 12273290705, N0 := 444414797667939120713875031618095, pe := [(5, 1), (13, 1), (23, 1), (149, 1), (20233, 1), (98605415761830028136093, 1)], hprime := hprime_1340, heq := rfl },
  { C := 125067215, D := 65691648, P := 126118819529, Q := 120055891200, lo := 1719635, hi := 3439267, k := 9172493753465, N0 := 248798068750915684809622879298574918535, pe := [(5, 1), (7, 1), (5171, 1), (1374688889968316074865999277832831, 1)], hprime := hprime_1341, heq := rfl },
  { C := 125067215, D := 65691648, P := 15150881741, Q := 14422531200, lo := 1720151, hi := 3440300, k := 1101577613885, N0 := 3590566935992868866889356325634674115, pe := [(5, 1), (7, 1), (719, 1), (1019, 1), (624731, 1), (224129412034531476180679, 1)], hprime := hprime_1342, heq := rfl },
  { C := 125067215, D := 65691648, P := 10439955091, Q := 9938073600, lo := 1723688, hi := 3447373, k := 757502144035, N0 := 1704843315400200741061062496448319965, pe := [(5, 1), (7, 1), (13, 1), (319159, 1), (41372778149, 1), (283760077687059353, 1)], hprime := hprime_1343, heq := rfl },
  { C := 125067215, D := 65691648, P := 121435135001, Q := 115597305600, lo := 17244415, hi := 34488826, k := 880723165385, N0 := 230661814062330948832926530935536418615, pe := [(5, 1), (7, 1), (31, 1), (193, 1), (10354133609, 1), (106383651099295112317387, 1)], hprime := hprime_1344, heq := rfl },
  { C := 125067215, D := 65691648, P := 7848550103, Q := 7471245600, lo := 1725177, hi := 3450352, k := 568983324455, N0 := 963531860909278319535895840358627545, pe := [(5, 1), (7, 1), (13, 1), (383, 1), (5529118646367763575794886181153, 1)], hprime := hprime_1345, heq := rfl },
  { C := 125067215, D := 65691648, P := 173382000521, Q := 165046896000, lo := 17281727, hi := 34563451, k := 1254759196985, N0 := 470213401280895341234483155186083043015, pe := [(5, 1), (7, 1), (23, 1), (945393671797109, 1), (617854808913140275247, 1)], hprime := hprime_1346, heq := rfl },
  { C := 125067215, D := 65691648, P := 86520436181, Q := 82361126400, lo := 1729967, hi := 3459932, k := 6254961708485, N0 := 117091295105613060052241362070592467515, pe := [(5, 1), (7, 2), (101, 1), (4731917361309883210840224775534147, 1)], hprime := hprime_1347, heq := rfl },
  { C := 125067215, D := 65691648, P := 183058564517, Q := 174258362880, lo := 1731203, hi := 3462404, k := 13224699442325, N0 := 524164149615399203096006712851005492075, pe := [(5, 2), (7, 1), (23, 1), (83717, 1), (450399571, 1), (25280630597, 1), (136616105657, 1)], hprime := hprime_1348, heq := rfl },
  { C := 125067215, D := 65691648, P := 126081158323, Q := 120020040000, lo := 1731709, hi := 3463415, k := 9105820159555, N0 := 248649499331961684370885641542448640445, pe := [(5, 1), (7, 1), (7104271409484619553453875472641389727, 1)], hprime := hprime_1349, heq := rfl },
  { C := 125067215, D := 65691648, P := 86513546377, Q := 82354567680, lo := 1734725, hi := 3469448, k := 6237308743225, N0 := 117072647211133337265525675185446687175, pe := [(5, 2), (7, 1), (47, 1), (449, 1), (31701016703416125605844984852647, 1)], hprime := hprime_1350, heq := rfl },
  { C := 125067215, D := 65691648, P := 20496756121, Q := 19511412480, lo := 1736006, hi := 3472010, k := 1476650261065, N0 := 6571393529045484631590556496514590135, pe := [(5, 1), (7, 1), (53, 1), (71, 1), (317, 1), (1997881053761, 1), (78781876760831131, 1)], hprime := hprime_1351, heq := rfl },
  { C := 125067215, D := 65691648, P := 126067463339, Q := 120007003200, lo := 1736144, hi := 3472285, k := 9081575216315, N0 := 248595485090092417308042466500815055685, pe := [(5, 1), (7, 1), (7102728145431211923086927614309001591, 1)], hprime := hprime_1352, heq := rfl },
  { C := 125067215, D := 65691648, P := 183024468097, Q := 174225905280, lo := 1736419, hi := 3472835, k := 13182522063025, N0 := 523968905652673697864654155060941719375, pe := [(5, 4), (7, 1), (23, 1), (424573, 1), (769702236607, 1), (15933988545542581, 1)], hprime := hprime_1353, heq := rfl },
  { C := 125067215, D := 65691648, P := 6506716441, Q := 6193918080, lo := 1737231, hi := 3474458, k := 468433809865, N0 := 662233230799316471711049311811489335, pe := [(5, 1), (7, 1), (197, 1), (821, 1), (116985905831127336656962372213, 1)], hprime := hprime_1354, heq := rfl },
  { C := 125067215, D := 65691648, P := 183014239171, Q := 174216168000, lo := 1737990, hi := 3475977, k := 13169868849235, N0 := 523910339555932761373698390983557070765, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (3251, 1), (10536358004581742321520672563617, 1)], hprime := hprime_1355, heq := rfl },
  { C := 125067215, D := 65691648, P := 183007419887, Q := 174209676480, lo := 1739039, hi := 3478075, k := 13161433373375, N0 := 523871297309920012707535574742129993025, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (25031, 1), (415814083, 1), (266062377325186761131, 1)], hprime := hprime_1356, heq := rfl },
  { C := 125067215, D := 65691648, P := 126057192101, Q := 119997225600, lo := 1739485, hi := 3478967, k := 9063391508885, N0 := 248554978259175823594754258760343275115, pe := [(5, 1), (7, 1), (41, 1), (577, 1), (1601, 1), (2377, 1), (78881332461808746995357801, 1)], hprime := hprime_1357, heq := rfl },
  { C := 125067215, D := 65691648, P := 66234635351, Q := 63050527680, lo := 1739836, hi := 3479668, k := 4761247515815, N0 := 68621073390947735161546250710045719385, pe := [(5, 1), (7, 1), (53, 1), (577, 1), (265871, 1), (4567344515347, 1), (52796245452563, 1)], hprime := hprime_1358, heq := rfl },
  { C := 125067215, D := 65691648, P := 182993781319, Q := 174196693440, lo := 1741141, hi := 3482280, k := 13144562421655, N0 := 523793217182249416961948405803666288745, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (41, 1), (933536304093407267993171098503197, 1)], hprime := hprime_1359, heq := rfl },
  { C := 125067215, D := 65691648, P := 86503211671, Q := 82344729600, lo := 1741913, hi := 3483823, k := 6210829295335, N0 := 117044678153872946529829348390618128665, pe := [(5, 1), (7, 1), (5139131, 1), (7090308181919, 1), (91775936919990871, 1)], hprime := hprime_1360, heq := rfl },
  { C := 125067215, D := 65691648, P := 182966504183, Q := 174170727360, lo := 1745362, hi := 3490721, k := 13110820518215, N0 := 523637074384327831817727922104300684985, pe := [(5, 1), (7, 1), (23, 1), (1757971, 1), (370017956919941582299173041287, 1)], hprime := hprime_1361, heq := rfl },
  { C := 125067215, D := 65691648, P := 14654001347, Q := 13949537280, lo := 1748051, hi := 3496099, k := 1048445736275, N0 := 3358920004194633468398755813811006125, pe := [(5, 3), (7, 1), (115879101687911, 1), (33127334119470978337, 1)], hprime := hprime_1362, heq := rfl },
  { C := 125067215, D := 65691648, P := 182942636689, Q := 174148007040, lo := 1749073, hi := 3498144, k := 13081296352705, N0 := 523500468530199139258515776874064005695, pe := [(5, 1), (7, 1), (23, 1), (650311141031303278582007176241073299, 1)], hprime := hprime_1363, heq := rfl },
  { C := 125067215, D := 65691648, P := 173368361953, Q := 165033912960, lo := 17515878, hi := 35031754, k := 1237888245265, N0 := 470139428011187138609790181519033917935, pe := [(5, 1), (7, 1), (23, 1), (431, 1), (1355044394838486658528599332821357, 1)], hprime := hprime_1364, heq := rfl },
  { C := 125067215, D := 65691648, P := 33942561227, Q := 32310835200, lo := 1752394, hi := 3504784, k := 2422460946395, N0 := 18020897900226579949957663262780909605, pe := [(5, 1), (7, 1), (1553, 1), (95188619, 1), (3482987372514724348265429, 1)], hprime := hprime_1365, heq := rfl },
  { C := 125067215, D := 65691648, P := 126016107149, Q := 119958115200, lo := 1752986, hi := 3505969, k := 8990656679165, N0 := 248392983939669648031694343862056792835, pe := [(5, 1), (7, 1), (99817, 1), (24399871, 1), (2913930820941134123282183, 1)], hprime := hprime_1366, heq := rfl },
  { C := 125067215, D := 65691648, P := 126009259657, Q := 119951596800, lo := 1755258, hi := 3510512, k := 8978534207545, N0 := 248365990020399094216309922766680256455, pe := [(5, 1), (7, 1), (734597419, 1), (22895677714999, 1), (421911321952273, 1)], hprime := hprime_1367, heq := rfl },
  { C := 125067215, D := 65691648, P := 126005835911, Q := 119948337600, lo := 1756396, hi := 3512788, k := 8972472971735, N0 := 248352493610833153963452594153385332265, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (21839, 1), (1315439198072847448977732828763, 1)], hprime := hprime_1368, heq := rfl },
  { C := 125067215, D := 65691648, P := 182891492059, Q := 174099320640, lo := 1757082, hi := 3514161, k := 13018030283755, N0 := 523207801709803266306429339401782682645, pe := [(5, 1), (7, 1), (23, 1), (40866109788382927, 1), (15904317370294257407, 1)], hprime := hprime_1369, heq := rfl },
  { C := 125067215, D := 65691648, P := 50801386241, Q := 48359203200, lo := 1758513, hi := 3517023, k := 3613048558385, N0 := 40368102099139375933624063351669009615, pe := [(5, 1), (7, 2), (577, 1), (2131, 1), (6823045429747, 1), (19639694204407643, 1)], hprime := hprime_1370, heq := rfl },
  { C := 125067215, D := 65691648, P := 182881263133, Q := 174089583360, lo := 1758693, hi := 3517384, k := 13005377069965, N0 := 523149278165522620286173594882204933235, pe := [(5, 1), (7, 1), (23, 1), (938089, 1), (286898621951, 1), (2414666986034772193, 1)], hprime := hprime_1371, heq := rfl },
  { C := 125067215, D := 65691648, P := 86479097357, Q := 82321774080, lo := 1758925, hi := 3517848, k := 6149043916925, N0 := 116979430014408270886964869022838681475, pe := [(5, 2), (7, 1), (13, 1), (1274854354200541, 1), (40333650277178584789, 1)], hprime := hprime_1372, heq := rfl },
  { C := 125067215, D := 65691648, P := 24703721923, Q := 23516136000, lo := 1759650, hi := 3519296, k := 1755820201555, N0 := 9545792397379186028712370482597718445, pe := [(5, 1), (7, 1), (1061108183, 1), (257030272698787881372947369, 1)], hprime := hprime_1373, heq := rfl },
  { C := 125067215, D := 65691648, P := 182874443849, Q := 174083091840, lo := 1759769, hi := 3519535, k := 12996941594105, N0 := 523110264287816731933810791679315788295, pe := [(5, 1), (7, 1), (23, 1), (918785201, 1), (707266959194708025230699819, 1)], hprime := hprime_1374, heq := rfl },
  { C := 125067215, D := 65691648, P := 43431281099, Q := 41343402240, lo := 1761746, hi := 3523489, k := 3083210913755, N0 := 29504787062417604971506881311299012645, pe := [(5, 1), (7, 1), (599, 1), (7674750058273, 1), (183372150032429782561, 1)], hprime := hprime_1375, heq := rfl },
  { C := 125067215, D := 65691648, P := 125988717181, Q := 119932041600, lo := 1762109, hi := 3524215, k := 8942166792685, N0 := 248285017063696819247514770430844151315, pe := [(5, 1), (7, 1), (59, 1), (1723, 1), (419597, 1), (1896317, 1), (87700458977998801313, 1)], hprime := hprime_1376, heq := rfl },
  { C := 125067215, D := 65691648, P := 28907433227, Q := 27517761600, lo := 1762694, hi := 3525385, k := 2051050880795, N0 := 13070923317610490520896364925514367205, pe := [(5, 1), (7, 1), (31, 1), (107, 1), (52605874487, 1), (2140220435430364164797, 1)], hprime := hprime_1377, heq := rfl },
  { C := 125067215, D := 65691648, P := 182843757071, Q := 174053880000, lo := 1764628, hi := 3529252, k := 12958981952735, N0 := 522934719841104203393474339386925247265, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (49969872894515451829285651159763521, 1)], hprime := hprime_1378, heq := rfl },
  { C := 125067215, D := 65691648, P := 9401428453, Q := 8949467520, lo := 17659035, hi := 35318068, k := 66584077525, N0 := 1382530348208175111899391929772120875, pe := [(5, 3), (7, 2), (225719240523783691738676233432183, 1)], hprime := hprime_1379, heq := rfl },
  { C := 125067215, D := 65691648, P := 125975022197, Q := 119919004800, lo := 1766707, hi := 3533412, k := 8917921849445, N0 := 248231042426819791332783094665531334555, pe := [(5, 1), (7, 1), (8243, 1), (860404646112960923841122665692211, 1)], hprime := hprime_1380, heq := rfl },
  { C := 125067215, D := 65691648, P := 182830118503, Q := 174040896960, lo := 1766796, hi := 3533589, k := 12942111001015, N0 := 522856709543112033035702587158708762185, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (2137, 1), (423803, 1), (956017865081, 1), (17445514925309, 1)], hprime := hprime_1381, heq := rfl },
  { C := 125067215, D := 65691648, P := 6530308907, Q := 6216376320, lo := 1767773, hi := 3535542, k := 462009766715, N0 := 667044265142240878296551834772466885, pe := [(5, 1), (7, 1), (331, 1), (467, 1), (1933, 1), (63783725490022337657812771, 1)], hprime := hprime_1382, heq := rfl },
  { C := 125067215, D := 65691648, P := 33939003493, Q := 32307448320, lo := 1769429, hi := 3538856, k := 2398886480725, N0 := 18017120231204102201920082604084245675, pe := [(5, 2), (7, 1), (2915831, 1), (40411597, 1), (57007739, 1), (15326576209757, 1)], hprime := hprime_1383, heq := rfl },
  { C := 125067215, D := 65691648, P := 125964750959, Q := 119909227200, lo := 1770173, hi := 3540342, k := 8899738142015, N0 := 248190565299647376980578511382300129985, pe := [(5, 1), (7, 1), (3848374757, 1), (1842637335582479923229713903, 1)], hprime := hprime_1384, heq := rfl },
  { C := 125067215, D := 65691648, P := 182802841367, Q := 174014930880, lo := 1771150, hi := 3542298, k := 12908369097575, N0 := 522700706404547298667112936879837596825, pe := [(5, 2), (7, 1), (23, 1), (37, 1), (3509825122743309039228557575154189, 1)], hprime := hprime_1385, heq := rfl },
  { C := 125067215, D := 65691648, P := 28092958961, Q := 26742441600, lo := 1772590, hi := 3545177, k := 1982133949985, N0 := 12344746402576705046595118306363714015, pe := [(5, 1), (7, 2), (17, 1), (149, 1), (21187, 1), (20331263, 1), (526172701, 1), (87764475439, 1)], hprime := hprime_1386, heq := rfl },
  { C := 125067215, D := 65691648, P := 14987255989, Q := 14266771200, lo := 1774179, hi := 3548355, k := 1056497574565, N0 := 3513431199666328056193070957273177435, pe := [(5, 1), (23, 1), (6738929, 1), (4533595123093360663087524361, 1)], hprime := hprime_1387, heq := rfl },
  { C := 125067215, D := 65691648, P := 182772154589, Q := 173985719040, lo := 1776076, hi := 3552149, k := 12870409456205, N0 := 522525230696424470117907285411596662195, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (137647693, 1), (70382979163908381461086129, 1)], hprime := hprime_1388, heq := rfl },
  { C := 125067215, D := 65691648, P := 125944208483, Q := 119889672000, lo := 1777146, hi := 3554289, k := 8863370727155, N0 := 248109620946550608063197219634917912845, pe := [(5, 1), (7, 1), (29, 1), (569, 1), (924816343851931, 1), (464525757669630857, 1)], hprime := hprime_1389, heq := rfl },
  { C := 125067215, D := 65691648, P := 66203440829, Q := 63020832000, lo := 1777974, hi := 3555945, k := 4656921950765, N0 := 68556450841591796819302518925623969235, pe := [(5, 1), (7, 2), (83, 1), (1297, 1), (84299, 1), (9883589, 1), (3119802294301343323, 1)], hprime := hprime_1390, heq := rfl },
  { C := 125067215, D := 65691648, P := 182758516021, Q := 173972736000, lo := 1778274, hi := 3556546, k := 12853538504485, N0 := 522447250948916610867304777994113335515, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (247751381, 1), (27005905877836637858314339, 1)], hprime := hprime_1391, heq := rfl },
  { C := 125067215, D := 65691648, P := 182751696737, Q := 173966244480, lo := 1779376, hi := 3558749, k := 12845103028625, N0 := 522408263257340132035372756057566897775, pe := [(5, 2), (7, 1), (23, 1), (59, 1), (1987, 1), (17849903, 1), (62023806199702279205849, 1)], hprime := hprime_1392, heq := rfl },
  { C := 125067215, D := 65691648, P := 10432613549, Q := 9931084800, lo := 1782157, hi := 3564311, k := 732134804765, N0 := 1702446380345737128438537681404523235, pe := [(5, 1), (7, 1), (13, 1), (7547, 1), (8299453, 1), (59736287142620560561387, 1)], hprime := hprime_1393, heq := rfl },
  { C := 125067215, D := 65691648, P := 125927089753, Q := 119873376000, lo := 1783001, hi := 3565999, k := 8833064548105, N0 := 248042177403574472637352311975977371895, pe := [(5, 1), (7, 1), (31, 1), (787, 1), (190639, 1), (1523734543694005277627831359, 1)], hprime := hprime_1394, heq := rfl },
  { C := 125067215, D := 65691648, P := 182727829243, Q := 173943524160, lo := 1783242, hi := 3566481, k := 12815578863115, N0 := 522271817793254072788799146083679300085, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (1951, 1), (122480381, 1), (39047203277, 1), (1037796441293, 1)], hprime := hprime_1395, heq := rfl },
  { C := 125067215, D := 65691648, P := 614228383, Q := 584700480, lo := 1786533, hi := 3573064, k := 42999418735, N0 := 5901290081578667093885130865438865, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (2111, 1), (169780817, 1), (29686227304838851, 1)], hprime := hprime_1396, heq := rfl },
  { C := 125067215, D := 65691648, P := 182707371391, Q := 173924049600, lo := 1786570, hi := 3573138, k := 12790272435535, N0 := 522154878722476595020064629768187468465, pe := [(5, 1), (7, 1), (23, 1), (1193, 1), (63781, 1), (537067, 1), (12303589, 1), (1290064453524247, 1)], hprime := hprime_1397, heq := rfl },
  { C := 125067215, D := 65691648, P := 66196508713, Q := 63014232960, lo := 1786683, hi := 3573362, k := 4633738491865, N0 := 68542094409281781940709515216156215335, pe := [(5, 1), (7, 1), (313, 1), (8009, 1), (1381507, 1), (565475255486303632693199, 1)], hprime := hprime_1398, heq := rfl },
  { C := 125067215, D := 65691648, P := 125913394769, Q := 119860339200, lo := 1787714, hi := 3575425, k := 8808819604865, N0 := 247988229170025604154694969061545067135, pe := [(5, 1), (7, 1), (614974793387, 1), (11521412019610467808884703, 1)], hprime := hprime_1399, heq := rfl },
  { C := 125067215, D := 65691648, P := 173347904101, Q := 165014438400, lo := 17879323, hi := 35758642, k := 1212581817685, N0 := 470028479017512088639596879879436358315, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (18787, 1), (19013, 1), (56747, 1), (19340459, 1), (36326760294401, 1)], hprime := hprime_1400, heq := rfl },
  { C := 125067215, D := 65691648, P := 125903123531, Q := 119850561600, lo := 1791266, hi := 3582529, k := 8790635897435, N0 := 247947771845349309376546135416474246565, pe := [(5, 1), (7, 1), (431, 1), (16436710099128227336860864131022489, 1)], hprime := hprime_1401, heq := rfl },
  { C := 125067215, D := 65691648, P := 10431484081, Q := 9930009600, lo := 1791514, hi := 3583024, k := 728232137185, N0 := 1702077770767395634322700416585526815, pe := [(5, 1), (7, 1), (167, 1), (17159, 1), (296583797777, 1), (57221005894878389, 1)], hprime := hprime_1402, heq := rfl },
  { C := 125067215, D := 65691648, P := 84308809097, Q := 80255777280, lo := 17921462, hi := 35842921, k := 588359860025, N0 := 111181592883848873896865044864744882375, pe := [(5, 3), (7, 1), (3733, 1), (34038220621897018528755897551489, 1)], hprime := hprime_1403, heq := rfl },
  { C := 125067215, D := 65691648, P := 7179057647, Q := 6833937600, lo := 1794613, hi := 3589222, k := 500311586495, N0 := 806161551743315279382157036345821505, pe := [(5, 1), (7, 1), (113, 1), (2141268761, 1), (95192868215269529916851, 1)], hprime := hprime_1404, heq := rfl },
  { C := 125067215, D := 65691648, P := 182649407477, Q := 173868871680, lo := 1796072, hi := 3592141, k := 12718570890725, N0 := 521823622457889013025930968784988379675, pe := [(5, 2), (7, 1), (23, 1), (59, 1), (2197383398075119541113510764438313, 1)], hprime := hprime_1405, heq := rfl },
  { C := 125067215, D := 65691648, P := 86427423827, Q := 82272583680, lo := 1796557, hi := 3593110, k := 6016646677475, N0 := 116839673830800507428553748101179472925, pe := [(5, 2), (7, 1), (257, 1), (7741, 1), (335600111505489119150087610863, 1)], hprime := hprime_1406, heq := rfl },
  { C := 125067215, D := 65691648, P := 182625539983, Q := 173846151360, lo := 1800016, hi := 3600029, k := 12689046725215, N0 := 521687253370013731547280470837933677985, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (5209, 1), (1357602775159, 1), (4823182217841548993, 1)], hprime := hprime_1407, heq := rfl },
  { C := 125067215, D := 65691648, P := 182618720699, Q := 173839659840, lo := 1801146, hi := 3602289, k := 12680611249355, N0 := 521648294046744113029148461939925173045, pe := [(5, 1), (7, 1), (23, 1), (648010303163657283266022934086863569, 1)], hprime := hprime_1408, heq := rfl },
  { C := 125067215, D := 65691648, P := 125872309817, Q := 119821228800, lo := 1802010, hi := 3604017, k := 8736084775145, N0 := 247826419673816544616155384119422168855, pe := [(5, 1), (7, 1), (13, 1), (544673449832563834321220624438290481, 1)], hprime := hprime_1409, heq := rfl },
  { C := 125067215, D := 65691648, P := 31698276331, Q := 30174439680, lo := 1802752, hi := 3605500, k := 2199092997115, N0 := 15716596128455006557191577546503214085, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (3345841, 1), (738462271, 1), (464814942740985631, 1)], hprime := hprime_1410, heq := rfl },
  { C := 125067215, D := 65691648, P := 66182644481, Q := 63001034880, lo := 1804364, hi := 3608724, k := 4587371574065, N0 := 68513386054712872520147802364933885135, pe := [(5, 1), (7, 1), (79, 1), (103, 1), (443, 1), (543049408631402584815554448871, 1)], hprime := hprime_1411, heq := rfl },
  { C := 125067215, D := 65691648, P := 23972179177, Q := 22819749120, lo := 18046880, hi := 36093757, k := 166130317465, N0 := 8988806104094853692777291996374796135, pe := [(5, 1), (7, 1), (43, 1), (977, 1), (7229, 1), (845654032312220661786392419, 1)], hprime := hprime_1412, heq := rfl },
  { C := 125067215, D := 65691648, P := 125862038579, Q := 119811451200, lo := 1805621, hi := 3611240, k := 8717901067715, N0 := 247785975550804329554043716899791604285, pe := [(5, 1), (7, 1), (61, 1), (17457697, 1), (6648013477483812772465769003, 1)], hprime := hprime_1413, heq := rfl },
  { C := 125067215, D := 65691648, P := 934499183, Q := 889574400, lo := 18059607, hi := 36119210, k := 6471637055, N0 := 13659815524453715620514362114090945, pe := [(5, 1), (13, 1), (97, 1), (953, 1), (2273352820377524062418917033, 1)], hprime := hprime_1414, heq := rfl },
  { C := 125067215, D := 65691648, P := 182588033921, Q := 173810448000, lo := 1806251, hi := 3612498, k := 12642651607985, N0 := 521472995094994798742850584019497512015, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (54087286225943, 1), (704517571820747121733, 1)], hprime := hprime_1415, heq := rfl },
  { C := 125067215, D := 65691648, P := 182584624279, Q := 173807202240, lo := 1806820, hi := 3613636, k := 12638433870055, N0 := 521453519252170528372180735171834904345, pe := [(5, 1), (7, 1), (23, 1), (37103643150247, 1), (17458348881645980207507, 1)], hprime := hprime_1416, heq := rfl },
  { C := 125067215, D := 65691648, P := 10885966129, Q := 10362643200, lo := 1809155, hi := 3618306, k := 752549626465, N0 := 1853621915926480921725864679112965535, pe := [(5, 1), (7, 1), (13, 1), (607, 1), (3331, 1), (2014867237734061530374190781, 1)], hprime := hprime_1417, heq := rfl },
  { C := 125067215, D := 65691648, P := 125851767341, Q := 119801673600, lo := 1809248, hi := 3618492, k := 8699717360285, N0 := 247745534728208134420941341286521103715, pe := [(5, 1), (7, 1), (13669, 1), (195193, 1), (2652997305182649391456659797, 1)], hprime := hprime_1418, heq := rfl },
  { C := 125067215, D := 65691648, P := 12871007293, Q := 12252257136, lo := 1809539, hi := 3619075, k := 889587001261, N0 := 2591267636211098504574998266707941459, pe := [(7, 1), (17, 1), (23, 1), (24861400536828139, 1), (38081310292603913, 1)], hprime := hprime_1419, heq := rfl },
  { C := 125067215, D := 65691648, P := 182567576069, Q := 173790973440, lo := 1809670, hi := 3619338, k := 12617345180405, N0 := 521356145493492803502254570364009929995, pe := [(5, 1), (7, 1), (23, 1), (661, 1), (21863, 1), (28231758188357, 1), (1587411334664209, 1)], hprime := hprime_1420, heq := rfl },
  { C := 125067215, D := 65691648, P := 50776926379, Q := 48335918400, lo := 1811283, hi := 3622563, k := 3506097481915, N0 := 40329237904884900057490368765309622085, pe := [(5, 1), (7, 2), (164609134305652653295879056184937233, 1)], hprime := hprime_1421, heq := rfl },
  { C := 125067215, D := 65691648, P := 28900247239, Q := 27510920640, lo := 1812054, hi := 3624105, k := 1994684460055, N0 := 13064425422005313134566836944498234345, pe := [(5, 1), (7, 1), (67, 1), (5571183548829557839900570125585601, 1)], hprime := hprime_1422, heq := rfl },
  { C := 125067215, D := 65691648, P := 182547118217, Q := 173771498880, lo := 1813104, hi := 3626205, k := 12592038752825, N0 := 521239308985055513021873947341693701575, pe := [(5, 2), (7, 1), (23, 1), (147759103, 1), (876429585778419843280082561, 1)], hprime := hprime_1423, heq := rfl },
  { C := 125067215, D := 65691648, P := 10241168723, Q := 9748838400, lo := 18133746, hi := 36267490, k := 70632649955, N0 := 1640536980135053706797579009407798045, pe := [(5, 1), (7, 1), (626887, 1), (3150319, 1), (23734177382182809412679, 1)], hprime := hprime_1424, heq := rfl },
  { C := 125067215, D := 65691648, P := 182536889291, Q := 173761761600, lo := 1814826, hi := 3629650, k := 12579385539035, N0 := 521180895640736132066764407317974844965, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (71, 1), (983, 1), (6703, 1), (13411, 1), (3837673997, 1), (625336565387, 1)], hprime := hprime_1425, heq := rfl },
  { C := 125067215, D := 65691648, P := 182533479649, Q := 173758515840, lo := 1815401, hi := 3630799, k := 12575167801105, N0 := 521161425253355488679517637900800301295, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (71329571, 1), (30355373602614098677027811, 1)], hprime := hprime_1426, heq := rfl },
  { C := 125067215, D := 65691648, P := 66172246307, Q := 62991136320, lo := 1817861, hi := 3635718, k := 4552596385715, N0 := 68491858735080920749272775473266167885, pe := [(5, 1), (7, 1), (17, 1), (44617249, 1), (2579996978791425279381978367, 1)], hprime := hprime_1427, heq := rfl },
  { C := 125067215, D := 65691648, P := 182513021797, Q := 173739041280, lo := 1818858, hi := 3637713, k := 12549861373525, N0 := 521044610566692706132829332600436328875, pe := [(5, 3), (7, 1), (23, 1), (1023079, 1), (180365464973, 1), (140306070947619013, 1)], hprime := hprime_1428, heq := rfl },
  { C := 125067215, D := 65691648, P := 86396419709, Q := 82243069440, lo := 1819941, hi := 3639879, k := 5937208333805, N0 := 116755860216848234952538806421801560595, pe := [(5, 1), (7, 1), (4079, 1), (21744345276791, 1), (37610629524572040953, 1)], hprime := hprime_1429, heq := rfl },
  { C := 125067215, D := 65691648, P := 182506202513, Q := 173732549760, lo := 1820013, hi := 3640023, k := 12541425897665, N0 := 521005675247375046341758873196575305535, pe := [(5, 1), (7, 1), (23, 1), (10739, 1), (31565041, 1), (2191216397, 1), (871346928032629, 1)], hprime := hprime_1430, heq := rfl },
  { C := 125067215, D := 65691648, P := 10428095677, Q := 9926784000, lo := 1820195, hi := 3640388, k := 716524134445, N0 := 1700972181489661958343085875967385555, pe := [(5, 1), (7, 1), (14221, 1), (3417425299586450537621597589013, 1)], hprime := hprime_1431, heq := rfl },
  { C := 125067215, D := 65691648, P := 60798791, Q := 57876000, lo := 1821932, hi := 3643862, k := 4173558935, N0 := 57819866302566759802873532681065, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (148139, 1), (192007, 1), (641197, 1), (10112732327, 1)], hprime := hprime_1432, heq := rfl },
  { C := 125067215, D := 65691648, P := 33928330291, Q := 32297287680, lo := 1822607, hi := 3645210, k := 2328163083715, N0 := 18005789600091398889565324378521639485, pe := [(5, 1), (7, 1), (29351591285683, 1), (17527197296526805656037, 1)], hprime := hprime_1433, heq := rfl },
  { C := 125067215, D := 65691648, P := 24128800571, Q := 22968852480, lo := 1822897, hi := 3645792, k := 1655454794315, N0 := 9106650393273733023520932099454696885, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (131, 1), (240287, 1), (8357815068160035613860367, 1)], hprime := hprime_1434, heq := rfl },
  { C := 125067215, D := 65691648, P := 50053613317, Q := 47647353600, lo := 18229591, hi := 36459180, k := 343401363445, N0 := 39188428702489773455668647955537004555, pe := [(5, 1), (7, 1), (382549, 1), (2926865294379825363598138349077, 1)], hprime := hprime_1435, heq := rfl },
  { C := 125067215, D := 65691648, P := 31694704493, Q := 30171039360, lo := 1823627, hi := 3647250, k := 2173675033565, N0 := 15713054260550888550792530504420633635, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (3541, 1), (1150151, 1), (58169271731, 1), (4336473674293, 1)], hprime := hprime_1436, heq := rfl },
  { C := 125067215, D := 65691648, P := 121407745033, Q := 115571232000, lo := 18245040, hi := 36490078, k := 832233278905, N0 := 230557772481144488950464441335226561095, pe := [(5, 1), (7, 1), (89, 1), (74015336270030333531449258855610453, 1)], hprime := hprime_1437, heq := rfl },
  { C := 125067215, D := 65691648, P := 43410188567, Q := 41323322880, lo := 1824972, hi := 3649941, k := 2974947081575, N0 := 29476135264969446497719646423371612825, pe := [(5, 2), (7, 1), (2050767866751887, 1), (82132678879811242457, 1)], hprime := hprime_1438, heq := rfl },
  { C := 125067215, D := 65691648, P := 10427530943, Q := 9926246400, lo := 1825067, hi := 3650131, k := 714572800655, N0 := 1700787951530894588275135135382527345, pe := [(5, 1), (7, 1), (3438527, 1), (4814356193239, 1), (2935428244930339, 1)], hprime := hprime_1439, heq := rfl },
  { C := 125067215, D := 65691648, P := 182472106093, Q := 173700092160, lo := 1825814, hi := 3651624, k := 12499248518365, N0 := 520811020472561255320098893899222444835, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (10273, 1), (3704572304139101579279522836567, 1)], hprime := hprime_1440, heq := rfl },
  { C := 125067215, D := 65691648, P := 20124488093, Q := 19157040000, lo := 1826881, hi := 3653760, k := 1377711669005, N0 := 6334857935582633480843450074909130995, pe := [(5, 1), (7, 1), (14431, 1), (12542162082783360188569151875247, 1)], hprime := hprime_1441, heq := rfl },
  { C := 125067215, D := 65691648, P := 50769937847, Q := 48329265600, lo := 1826956, hi := 3653910, k := 3475540031495, N0 := 40318137287230832626005889632532416505, pe := [(5, 1), (7, 1), (113, 1), (401, 1), (1259, 1), (2341, 1), (8625463765177662156584869, 1)], hprime := hprime_1442, heq := rfl },
  { C := 125067215, D := 65691648, P := 86386085003, Q := 82233231360, lo := 1827875, hi := 3655748, k := 5910728885915, N0 := 116727929028232875060372447674278525285, pe := [(5, 1), (7, 1), (137, 1), (229, 1), (14321, 1), (7422963786331570351571238947, 1)], hprime := hprime_1443, heq := rfl },
  { C := 125067215, D := 65691648, P := 182451648241, Q := 173680617600, lo := 1829313, hi := 3658622, k := 12473942090785, N0 := 520694245065092587054056760498372533215, pe := [(5, 1), (7, 1), (23, 1), (3457, 1), (187105915287585576498510272791859, 1)], hprime := hprime_1444, heq := rfl },
  { C := 125067215, D := 65691648, P := 125793563659, Q := 119746267200, lo := 1830087, hi := 3660171, k := 8596676351515, N0 := 247516432408021182881314498709233920485, pe := [(5, 1), (7, 1), (37, 1), (113, 1), (28010631707621, 1), (60385535424934693471, 1)], hprime := hprime_1445, heq := rfl },
  { C := 125067215, D := 65691648, P := 66161848133, Q := 62981237760, lo := 1831565, hi := 3663128, k := 4517821197365, N0 := 68470334797987309230865969507383333835, pe := [(5, 1), (7, 1), (89, 1), (919, 1), (23918221808542438036621552670791, 1)], hprime := hprime_1446, heq := rfl },
  { C := 125067215, D := 65691648, P := 125783292421, Q := 119736489600, lo := 1833816, hi := 3667629, k := 8578492644085, N0 := 247476013588198453941607400471697179915, pe := [(5, 1), (7, 1), (13, 1), (103, 1), (1673453, 1), (316545653947, 1), (9968610233453381, 1)], hprime := hprime_1447, heq := rfl },
  { C := 125067215, D := 65691648, P := 86375750297, Q := 82223393280, lo := 1835881, hi := 3671760, k := 5884249438025, N0 := 116700001180968547301458733166223624375, pe := [(5, 4), (7, 2), (271, 1), (3371, 1), (4171254802422876984070528811, 1)], hprime := hprime_1448, heq := rfl },
  { C := 125067215, D := 65691648, P := 182403913253, Q := 173635176960, lo := 1837532, hi := 3675062, k := 12414893759765, N0 := 520421820031806212945240523914278003435, pe := [(5, 1), (7, 1), (23, 1), (29021, 1), (2649307, 1), (8408430844305165615348161, 1)], hprime := hprime_1449, heq := rfl },
  { C := 125067215, D := 65691648, P := 125773021183, Q := 119726712000, lo := 1837562, hi := 3675120, k := 8560308936655, N0 := 247435598068791744930909593840520503345, pe := [(5, 1), (7, 1), (6467195681, 1), (1093145911298302760032366907, 1)], hprime := hprime_1450, heq := rfl },
  { C := 125067215, D := 65691648, P := 12868109179, Q := 12249498240, lo := 1837645, hi := 3675287, k := 875783932555, N0 := 2590100814647791990198646554427241845, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (37, 1), (3371, 1), (1517439518466045292065783431, 1)], hprime := hprime_1451, heq := rfl },
  { C := 125067215, D := 65691648, P := 121404321287, Q := 115567972800, lo := 18378377, hi := 36756752, k := 826172043095, N0 := 230544768933704191429661325938367860905, pe := [(5, 1), (7, 1), (191, 1), (64439, 1), (535186400004243961787918137067, 1)], hprime := hprime_1452, heq := rfl },
  { C := 125067215, D := 65691648, P := 10425836741, Q := 9924633600, lo := 1839843, hi := 3679683, k := 708718799285, N0 := 1700235321518915179663257227087664715, pe := [(5, 1), (7, 2), (47, 1), (257, 1), (2237, 1), (3628987, 1), (70771853854023934207, 1)], hprime := hprime_1453, heq := rfl },
  { C := 125067215, D := 65691648, P := 182380045759, Q := 173612456640, lo := 1841672, hi := 3683340, k := 12385369594255, N0 := 520285634246836798109605494831622252145, pe := [(5, 1), (7, 1), (23, 1), (97607, 1), (168743, 1), (24290039, 1), (1615515062148725851, 1)], hprime := hprime_1454, heq := rfl },
  { C := 125067215, D := 65691648, P := 125752478707, Q := 119707156800, lo := 1845100, hi := 3690197, k := 8523941521795, N0 := 247354776931226386696541855397247342205, pe := [(5, 1), (7, 1), (277, 1), (613, 1), (1308731, 1), (4235242859, 1), (7509020766764047, 1)], hprime := hprime_1455, heq := rfl },
  { C := 125067215, D := 65691648, P := 173317217323, Q := 164985226560, lo := 18453852, hi := 36907700, k := 1174622176315, N0 := 469862080076495835109710784857236306885, pe := [(5, 1), (7, 1), (23, 1), (3259, 1), (340768339489, 1), (525570424497654702707, 1)], hprime := hprime_1456, heq := rfl },
  { C := 125067215, D := 65691648, P := 182352768623, Q := 173586490560, lo := 1846426, hi := 3692850, k := 12351627690815, N0 := 520130015171503403374000636459110792385, pe := [(5, 1), (7, 1), (23, 1), (1323104851163, 1), (488339410048367532542039, 1)], hprime := hprime_1457, heq := rfl },
  { C := 125067215, D := 65691648, P := 182349358981, Q := 173583244800, lo := 1847023, hi := 3694042, k := 12347409952885, N0 := 520110564423719817127076952991693279115, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (101, 1), (5520637, 1), (19639807088158466645055821, 1)], hprime := hprime_1458, heq := rfl },
  { C := 125067215, D := 65691648, P := 7841667523, Q := 7464693600, lo := 1847864, hi := 3695725, k := 530740547155, N0 := 961842676895733014958963346541244845, pe := [(5, 1), (7, 1), (13, 1), (311, 1), (6797234563412833574495341836269, 1)], hprime := hprime_1459, heq := rfl },
  { C := 125067215, D := 65691648, P := 182342539697, Q := 173576753280, lo := 1848216, hi := 3696429, k := 12338974477025, N0 := 520071664019241370029914201942955865375, pe := [(5, 3), (7, 1), (23, 1), (3408564157, 1), (7581512059485538425830599, 1)], hprime := hprime_1460, heq := rfl },
  { C := 125067215, D := 65691648, P := 125742207469, Q := 119697379200, lo := 1848894, hi := 3697784, k := 8505757814365, N0 := 247314371313067737472871923585150857635, pe := [(5, 1), (7, 1), (487, 1), (569, 1), (581351, 1), (43863335930788106028534937, 1)], hprime := hprime_1461, heq := rfl },
  { C := 125067215, D := 65691648, P := 10424707273, Q := 9923558400, lo := 1849830, hi := 3699657, k := 704816131705, N0 := 1699866951397864491915317216107516295, pe := [(5, 1), (7, 1), (48567627182796128340437634745929037, 1)], hprime := hprime_1462, heq := rfl },
  { C := 125067215, D := 65691648, P := 182328901129, Q := 173563770240, lo := 1850608, hi := 3701213, k := 12322103525305, N0 := 519993867574639377422327163389871489095, pe := [(5, 1), (7, 1), (23, 1), (51621117083859077, 1), (12513388928608243327, 1)], hprime := hprime_1463, heq := rfl },
  { C := 125067215, D := 65691648, P := 28082158823, Q := 26732160000, lo := 1853560, hi := 3707116, k := 1894819072055, N0 := 12335256223422401750173841770896127945, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (463, 1), (3444346746066699638867351920849, 1)], hprime := hprime_1464, heq := rfl },
  { C := 125067215, D := 65691648, P := 182308443277, Q := 173544295680, lo := 1854209, hi := 3708414, k := 12296797097725, N0 := 519877183818623642477792764421221052675, pe := [(5, 2), (7, 1), (23, 1), (227, 1), (39984547, 1), (14230391085226200095966723, 1)], hprime := hprime_1465, heq := rfl },
  { C := 125067215, D := 65691648, P := 66144517843, Q := 62964740160, lo := 1854882, hi := 3709760, k := 4459862550115, N0 := 68434469086249823927895117177100573085, pe := [(5, 1), (7, 1), (2280364661, 1), (857437662827131287839670371, 1)], hprime := hprime_1466, heq := rfl },
  { C := 125067215, D := 65691648, P := 8483268631, Q := 8075450880, lo := 1856403, hi := 3712803, k := 571524467815, N0 := 1125676581754287961012078241803711385, pe := [(5, 1), (7, 1), (23, 1), (73, 1), (27733, 1), (690713650657635852999712073, 1)], hprime := hprime_1467, heq := rfl },
  { C := 125067215, D := 65691648, P := 86348191081, Q := 82197158400, lo := 1857587, hi := 3715171, k := 5813637576985, N0 := 116625543257090941484701755204365879015, pe := [(5, 1), (7, 1), (163, 1), (492551, 1), (75508989363481, 1), (549652450235393, 1)], hprime := hprime_1468, heq := rfl },
  { C := 125067215, D := 65691648, P := 43399642301, Q := 41313283200, lo := 1858343, hi := 3716683, k := 2920815165485, N0 := 29461814585680182227454185747244482515, pe := [(5, 1), (7, 2), (233, 1), (64271, 1), (2329060241, 1), (3447797161130368369, 1)], hprime := hprime_1469, heq := rfl },
  { C := 125067215, D := 65691648, P := 182281166141, Q := 173518329600, lo := 1859032, hi := 3718062, k := 12263055194285, N0 := 519721625844258869956526395670175909715, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (877, 1), (748695091, 1), (35944209601, 1), (582027537647, 1)], hprime := hprime_1470, heq := rfl },
  { C := 125067215, D := 65691648, P := 33921214823, Q := 32290513920, lo := 1859890, hi := 3719777, k := 2281014152375, N0 := 17998237825978538291127138686919390025, pe := [(5, 2), (7, 1), (102847073291305933092155078210967943, 1)], hprime := hprime_1471, heq := rfl },
  { C := 125067215, D := 65691648, P := 172461397181, Q := 164170540800, lo := 185990127, hi := 371980251, k := 115969955885, N0 := 465233265907634662382559589248692316115, pe := [(5, 1), (7, 1), (23, 1), (577929522866626909791999489749928343, 1)], hprime := hprime_1472, heq := rfl },
  { C := 125067215, D := 65691648, P := 86344746179, Q := 82193879040, lo := 1860337, hi := 3720671, k := 5804811094355, N0 := 116616237687281756824233455078867728045, pe := [(5, 1), (7, 1), (13, 1), (83, 1), (8097347, 1), (11094011, 1), (736140791, 1), (46695745199, 1)], hprime := hprime_1473, heq := rfl },
  { C := 125067215, D := 65691648, P := 125707970009, Q := 119664787200, lo := 1861656, hi := 3723310, k := 8445145456265, N0 := 247179709755543495103483701368540815735, pe := [(5, 1), (7, 1), (59, 1), (1123, 1), (106589151660759723545537485578253, 1)], hprime := hprime_1474, heq := rfl },
  { C := 125067215, D := 65691648, P := 182257298647, Q := 173495609280, lo := 1863275, hi := 3726547, k := 12233531028775, N0 := 519585531710742388442399101019719633625, pe := [(5, 3), (7, 1), (23, 1), (619, 1), (11743, 1), (3551824105182013173257000537, 1)], hprime := hprime_1475, heq := rfl },
  { C := 125067215, D := 65691648, P := 182250479363, Q := 173489117760, lo := 1864491, hi := 3728979, k := 12225095552915, N0 := 519546650945860998485559435920739250285, pe := [(5, 1), (7, 1), (23, 1), (99119, 1), (791651148655319, 1), (8225037964272817, 1)], hprime := hprime_1476, heq := rfl },
  { C := 125067215, D := 65691648, P := 10423013071, Q := 9921945600, lo := 1865020, hi := 3730037, k := 698962130335, N0 := 1699314471046691837283375091461933665, pe := [(5, 1), (7, 1), (310567, 1), (2961289, 1), (157321237, 1), (335569328290849, 1)], hprime := hprime_1477, heq := rfl },
  { C := 125067215, D := 65691648, P := 18139113851, Q := 17267100480, lo := 18669665, hi := 37339327, k := 121513087115, N0 := 5146584583754423427088834408681140085, pe := [(5, 1), (7, 1), (1187, 1), (211897825163, 1), (584620247097009650951, 1)], hprime := hprime_1478, heq := rfl },
  { C := 125067215, D := 65691648, P := 9753785159, Q := 9284889600, lo := 1867831, hi := 3735659, k := 653099659415, N0 := 1488104950533523961857655830642036585, pe := [(5, 1), (7, 1), (19, 1), (5659, 1), (140829151, 1), (169661237, 1), (16549963183753, 1)], hprime := hprime_1479, heq := rfl },
  { C := 125067215, D := 65691648, P := 86334411473, Q := 82184040960, lo := 1868639, hi := 3737274, k := 5778331646465, N0 := 116588323205421557598330317528685364735, pe := [(5, 1), (7, 1), (19, 1), (521, 1), (8109443, 1), (41495849711895424085438453, 1)], hprime := hprime_1480, heq := rfl },
  { C := 125067215, D := 65691648, P := 125687427533, Q := 119645232000, lo := 1869402, hi := 3738802, k := 8408778041405, N0 := 247098930423247722636566989939161798595, pe := [(5, 1), (7, 1), (307, 1), (2707, 1), (6375769, 1), (1332427587871155444317057, 1)], hprime := hprime_1481, heq := rfl },
  { C := 125067215, D := 65691648, P := 7077530003, Q := 6737290560, lo := 1870092, hi := 3740182, k := 473328334115, N0 := 783520977653284309628721777264741085, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (77040631, 1), (28693395400363836014263, 1)], hprime := hprime_1482, heq := rfl },
  { C := 125067215, D := 65691648, P := 125680580041, Q := 119638713600, lo := 1871999, hi := 3743995, k := 8396655569785, N0 := 247072006912852260640047456446133294215, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (31, 1), (1033, 1), (1423, 1), (2591, 1), (7457, 1), (9907, 1), (36073, 1), (115601, 1), (444109, 1)], hprime := hprime_1483, heq := rfl },
  { C := 125067215, D := 65691648, P := 182206154017, Q := 173446922880, lo := 1872435, hi := 3744868, k := 12170264959825, N0 := 519293961434515539158351629075539174575, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (131, 1), (421241, 1), (49744789688101799687033819, 1)], hprime := hprime_1484, heq := rfl },
  { C := 125067215, D := 65691648, P := 86327521669, Q := 82177482240, lo := 1874215, hi := 3748427, k := 5760678681205, N0 := 116569715407154220410646361517157197195, pe := [(5, 1), (7, 2), (99173, 1), (391159, 1), (3500671, 1), (3503656949653663163, 1)], hprime := hprime_1485, heq := rfl },
  { C := 125067215, D := 65691648, P := 182195925091, Q := 173437185600, lo := 1874279, hi := 3748555, k := 12157611746035, N0 := 519235657199068697871703677661581597965, pe := [(5, 1), (7, 1), (23, 1), (1201, 1), (86143, 1), (137993, 1), (45180244033893018175087, 1)], hprime := hprime_1486, heq := rfl },
  { C := 125067215, D := 65691648, P := 7840291007, Q := 7463383200, lo := 1874554, hi := 3749105, k := 523091991695, N0 := 961505017929166893035570559008744305, pe := [(5, 1), (7, 1), (13, 1), (107, 1), (1453, 1), (116379829, 1), (5809614581, 1), (20103224849, 1)], hprime := hprime_1487, heq := rfl },
  { C := 125067215, D := 65691648, P := 182189105807, Q := 173430694080, lo := 1875510, hi := 3751017, k := 12149176270175, N0 := 519196789527252012675079403195772568225, pe := [(5, 2), (7, 1), (23, 1), (98299, 1), (1855921, 1), (707062049836234945288091, 1)], hprime := hprime_1488, heq := rfl },
  { C := 125067215, D := 65691648, P := 15501605909, Q := 14756394240, lo := 1876336, hi := 3752670, k := 1033260441605, N0 := 3758725178858800296680595085859020795, pe := [(5, 1), (7, 1), (29, 1), (3931, 1), (942044649228451953007255724263, 1)], hprime := hprime_1489, heq := rfl },
  { C := 125067215, D := 65691648, P := 12864245027, Q := 12245819712, lo := 1876527, hi := 3753051, k := 857379840947, N0 := 2588545461306025632165820917952142413, pe := [(7, 1), (17, 1), (23, 2), (4944343, 1), (18950233, 1), (438864061507840277, 1)], hprime := hprime_1490, heq := rfl },
  { C := 125067215, D := 65691648, P := 182178876881, Q := 173420956800, lo := 1877360, hi := 3754717, k := 12136523056385, N0 := 519138490747248798371854531212303055615, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (79, 1), (130175167, 1), (4823794108078585528088527, 1)], hprime := hprime_1491, heq := rfl },
  { C := 125067215, D := 65691648, P := 28670295623, Q := 27292009920, lo := 18777404, hi := 37554806, k := 190958996375, N0 := 12857345766680916856549894015850706025, pe := [(5, 2), (7, 2), (10495792462596666821673382870082209, 1)], hprime := hprime_1492, heq := rfl },
  { C := 125067215, D := 65691648, P := 182175467239, Q := 173417711040, lo := 1877978, hi := 3755952, k := 12132305318455, N0 := 519119058547973543868569317808544959945, pe := [(5, 1), (7, 1), (23, 1), (349, 1), (547, 1), (794779, 1), (4250225341557472537633577, 1)], hprime := hprime_1493, heq := rfl },
  { C := 125067215, D := 65691648, P := 173300169113, Q := 164968997760, lo := 18789373, hi := 37578744, k := 1153533486665, N0 := 469769648949744157221094584071597316535, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (125311, 1), (5495449109803, 1), (19707350112136573, 1)], hprime := hprime_1494, heq := rfl },
  { C := 125067215, D := 65691648, P := 121394050049, Q := 115558195200, lo := 18790391, hi := 37580780, k := 807988335665, N0 := 230505760491660645486591507485365136335, pe := [(5, 1), (7, 1), (47, 1), (201709, 1), (1303600048733, 1), (532900633522722659, 1)], hprime := hprime_1495, heq := rfl },
  { C := 125067215, D := 65691648, P := 182165238313, Q := 173407973760, lo := 1879833, hi := 3759662, k := 12119652104665, N0 := 519060764132325231152082909369465898535, pe := [(5, 1), (7, 1), (23, 1), (12569, 1), (1969249, 1), (5067210536587, 1), (5141052187321, 1)], hprime := hprime_1496, heq := rfl },
  { C := 125067215, D := 65691648, P := 12701950643, Q := 12091321536, lo := 18820465, hi := 37640928, k := 84407993411, N0 := 2523642443358720886771043441938021309, pe := [(7, 1), (17, 1), (19, 1), (23, 1), (293, 1), (2891201, 1), (96393257, 1), (594301551428603, 1)], hprime := hprime_1497, heq := rfl },
  { C := 125067215, D := 65691648, P := 20120782267, Q := 19153512000, lo := 1885293, hi := 3770583, k := 1334780475595, N0 := 6332524976821761853609941424070084405, pe := [(5, 1), (7, 1), (49463, 1), (156229, 1), (23413522701538225963197629, 1)], hprime := hprime_1498, heq := rfl },
  { C := 125067215, D := 65691648, P := 86313742061, Q := 82164364800, lo := 1885472, hi := 3770940, k := 5725372750685, N0 := 116532504265754255546281975146725041315, pe := [(5, 1), (7, 1), (690515677, 1), (4821758915516545203083139317, 1)], hprime := hprime_1499, heq := rfl },
  { C := 125067215, D := 65691648, P := 13231531849, Q := 12595443840, lo := 18859791, hi := 37719579, k := 87743866105, N0 := 2738465249378398741955542667725036295, pe := [(5, 1), (7, 2), (1069, 1), (1596277, 1), (2094721, 1), (3127008068539330267, 1)], hprime := hprime_1500, heq := rfl },
  { C := 125067215, D := 65691648, P := 11156057729, Q := 10619750400, lo := 1886238, hi := 3772474, k := 739704063665, N0 := 1946743324983850887865259648418560335, pe := [(5, 1), (7, 1), (17, 1), (521, 1), (28949, 1), (442450087, 1), (490293520820376991, 1)], hprime := hprime_1501, heq := rfl },
  { C := 125067215, D := 65691648, P := 66120255437, Q := 62941643520, lo := 1888561, hi := 3777120, k := 4378720443965, N0 := 68384272874996265681920954901700829635, pe := [(5, 1), (7, 1), (19, 1), (263, 1), (476348606509, 1), (820831360380682640257, 1)], hprime := hprime_1502, heq := rfl },
  { C := 125067215, D := 65691648, P := 182114093683, Q := 173359287360, lo := 1889166, hi := 3778330, k := 12056386035715, N0 := 518769341153076310420458582048463167485, pe := [(5, 1), (7, 1), (23, 1), (2473, 1), (260587935368100358616139314308049, 1)], hprime := hprime_1503, heq := rfl },
  { C := 125067215, D := 65691648, P := 6699035059, Q := 6376991040, lo := 1889639, hi := 3779275, k := 443381177155, N0 := 701958907329929760670465276702893245, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (197, 1), (8647, 1), (30111694970468063859329603, 1)], hprime := hprime_1504, heq := rfl },
  { C := 125067215, D := 65691648, P := 125629223851, Q := 119589825600, lo := 1891718, hi := 3783432, k := 8305737032635, N0 := 246870127340779911327115919671853751365, pe := [(5, 1), (7, 1), (7053432209736568895060454847767250039, 1)], hprime := hprime_1505, heq := rfl },
  { C := 125067215, D := 65691648, P := 182076587621, Q := 173323584000, lo := 1896074, hi := 3792145, k := 12009990918485, N0 := 518555682976856345792567432583714041515, pe := [(5, 1), (7, 1), (23, 1), (3590911, 1), (37261643, 1), (4814296965753722998451, 1)], hprime := hprime_1506, heq := rfl },
  { C := 125067215, D := 65691648, P := 10419624667, Q := 9918720000, lo := 1896176, hi := 3792348, k := 687254127595, N0 := 1698209779733798685183375252739472405, pe := [(5, 1), (7, 1), (41, 1), (2689, 1), (32603, 1), (66529, 1), (202899078547316508541, 1)], hprime := hprime_1507, heq := rfl },
  { C := 125067215, D := 65691648, P := 125615528867, Q := 119576788800, lo := 1897049, hi := 3794095, k := 8281492089395, N0 := 246816306723317146766151185536677254605, pe := [(5, 1), (7, 1), (19, 1), (371152340937319017693460429378462037, 1)], hprime := hprime_1508, heq := rfl },
  { C := 125067215, D := 65691648, P := 66113323321, Q := 62935044480, lo := 1898415, hi := 3796827, k := 4355536985065, N0 := 68369934482890732149825129463085786135, pe := [(5, 1), (7, 1), (17, 1), (53, 1), (3573257752531, 1), (606747483512850956131, 1)], hprime := hprime_1509, heq := rfl },
  { C := 125067215, D := 65691648, P := 86296517551, Q := 82147968000, lo := 1899739, hi := 3799475, k := 5681240337535, N0 := 116485998692381879798958102782355182465, pe := [(5, 1), (7, 1), (32257, 1), (758071, 1), (136104293607367767679763917, 1)], hprime := hprime_1510, heq := rfl },
  { C := 125067215, D := 65691648, P := 182052720127, Q := 173300863680, lo := 1900497, hi := 3800992, k := 11980466752975, N0 := 518419741595761419814286361986923557425, pe := [(5, 2), (7, 1), (23, 1), (71, 1), (647, 1), (2803838644234259368802216494921, 1)], hprime := hprime_1511, heq := rfl },
  { C := 125067215, D := 65691648, P := 10419059933, Q := 9918182400, lo := 1901472, hi := 3802940, k := 685302793805, N0 := 1698025699435838069095360295803894195, pe := [(5, 1), (7, 1), (19, 1), (14947, 1), (6043505243, 1), (28266997202327504923, 1)], hprime := hprime_1512, heq := rfl },
  { C := 125067215, D := 65691648, P := 182045900843, Q := 173294372160, lo := 1901765, hi := 3803527, k := 11972031277115, N0 := 518380904474429045724831332331847686085, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (37, 1), (47, 1), (59, 1), (13163, 1), (36677800800248499873587063, 1)], hprime := hprime_1513, heq := rfl },
  { C := 125067215, D := 65691648, P := 182042491201, Q := 173291126400, lo := 1902400, hi := 3804796, k := 11967813539185, N0 := 518361486459307221378446125447358556815, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (67, 1), (4729, 1), (584610683, 1), (182966837385622135753, 1)], hprime := hprime_1514, heq := rfl },
  { C := 125067215, D := 65691648, P := 125598410137, Q := 119560492800, lo := 1903757, hi := 3807512, k := 8251185910345, N0 := 246749039202528740887468496883606793655, pe := [(5, 1), (7, 1), (463753, 1), (15201998798161258926778971742261, 1)], hprime := hprime_1515, heq := rfl },
  { C := 125067215, D := 65691648, P := 43385580613, Q := 41299896960, lo := 1904811, hi := 3809618, k := 2848639277365, N0 := 29442725759375045388047956308683269835, pe := [(5, 1), (7, 1), (41, 1), (43, 1), (787, 1), (124777, 1), (41623210787, 1), (116738150035699, 1)], hprime := hprime_1516, heq := rfl },
  { C := 125067215, D := 65691648, P := 12861346913, Q := 12243060816, lo := 1906802, hi := 3813602, k := 843576772241, N0 := 2587379252856682609492934175520192879, pe := [(7, 1), (17, 2), (23, 1), (251, 1), (47791, 1), (7592719, 1), (473845213, 1), (1288494913, 1)], hprime := hprime_1517, heq := rfl },
  { C := 125067215, D := 65691648, P := 125588138899, Q := 119550715200, lo := 1907806, hi := 3815609, k := 8233002202915, N0 := 246708683090610390598937939166911269085, pe := [(5, 1), (7, 1), (1522074523, 1), (4631060707186268690039090797, 1)], hprime := hprime_1518, heq := rfl },
  { C := 125067215, D := 65691648, P := 125584715153, Q := 119547456000, lo := 1909160, hi := 3818316, k := 8226940967105, N0 := 246695231786730056042540929173870552895, pe := [(5, 1), (7, 1), (59, 1), (163, 1), (6173, 1), (1827599687729, 1), (64964446535574073, 1)], hprime := hprime_1519, heq := rfl },
  { C := 125067215, D := 65691648, P := 182004985139, Q := 173255423040, lo := 1909410, hi := 3818817, k := 11921418421955, N0 := 518147912296919112295270399212125616445, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (799275989287441, 1), (7973329866997542389, 1)], hprime := hprime_1520, heq := rfl },
  { C := 125067215, D := 65691648, P := 86282737943, Q := 82134850560, lo := 1911313, hi := 3822624, k := 5645934407015, N0 := 116448800916386043467604293369795564185, pe := [(5, 1), (7, 1), (29, 1), (89, 1), (127, 1), (6473543, 1), (1567953626622129276796351, 1)], hprime := hprime_1521, heq := rfl },
  { C := 125067215, D := 65691648, P := 181994756213, Q := 173245685760, lo := 1911331, hi := 3822660, k := 11908765208165, N0 := 518089672435707069413014785077927195035, pe := [(5, 1), (7, 1), (23, 1), (13709, 1), (46946506324285951642867317528443, 1)], hprime := hprime_1522, heq := rfl },
  { C := 125067215, D := 65691648, P := 181991346571, Q := 173242440000, lo := 1911973, hi := 3823942, k := 11904547470235, N0 := 518070259876028872050052657623926129765, pe := [(5, 1), (7, 1), (23, 1), (997319, 1), (1417979, 1), (455081194899488816896373, 1)], hprime := hprime_1523, heq := rfl },
  { C := 125067215, D := 65691648, P := 181984527287, Q := 173235948480, lo := 1913257, hi := 3826510, k := 11896111994375, N0 := 518031435847761202720813018602021612025, pe := [(5, 2), (7, 1), (23, 2), (478739, 1), (31462531, 1), (371509504911636700703, 1)], hprime := hprime_1524, heq := rfl },
  { C := 125067215, D := 65691648, P := 181970888719, Q := 173222965440, lo := 1915830, hi := 3831658, k := 11879241042655, N0 := 517953792155580765649072204102603027745, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (8144567845830344612769434768497571, 1)], hprime := hprime_1525, heq := rfl },
  { C := 125067215, D := 65691648, P := 125567596423, Q := 119531160000, lo := 1915957, hi := 3831912, k := 8196634788055, N0 := 246627980768021749808904698552600411945, pe := [(5, 1), (7, 1), (881, 1), (7998312980963896539935291018407667, 1)], hprime := hprime_1526, heq := rfl },
  { C := 125067215, D := 65691648, P := 7838226233, Q := 7461417600, lo := 1916085, hi := 3832167, k := 511619158505, N0 := 960998640626907047020477447229353495, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (47, 1), (6841, 1), (119267, 1), (1776691150543359603491, 1)], hprime := hprime_1527, heq := rfl },
  { C := 125067215, D := 65691648, P := 181950430867, Q := 173203490880, lo := 1919704, hi := 3839406, k := 11853934615075, N0 := 517837337528197364008307141214451279325, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (43, 1), (1039, 1), (10240281691, 1), (16541795535266872547, 1)], hprime := hprime_1528, heq := rfl },
  { C := 125067215, D := 65691648, P := 86272403237, Q := 82125012480, lo := 1920090, hi := 3840176, k := 5619454959125, N0 := 116420906482632037041217021256422007275, pe := [(5, 2), (7, 1), (163757149, 1), (3261234497, 1), (1245691874249664521, 1)], hprime := hprime_1529, heq := rfl },
  { C := 125067215, D := 65691648, P := 173279711261, Q := 164949523200, lo := 19208556, hi := 38417109, k := 1128227059085, N0 := 469658743599618123118285917875904268915, pe := [(5, 1), (7, 1), (23, 2), (21401, 1), (912490231, 1), (4667875417, 1), (278276894743, 1)], hprime := hprime_1530, heq := rfl },
  { C := 125067215, D := 65691648, P := 181940201941, Q := 173193753600, lo := 1921648, hi := 3843293, k := 11841281401285, N0 := 517779115124404927473005381257814662715, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (1201, 1), (2970943, 1), (636978664700902398734627, 1)], hprime := hprime_1531, heq := rfl },
  { C := 125067215, D := 65691648, P := 14971947901, Q := 14252198400, lo := 1922615, hi := 3845226, k := 973934760685, N0 := 3506257426194056488415882245238615315, pe := [(5, 1), (23, 1), (79, 1), (197, 1), (1959082118510769125442944243587, 1)], hprime := hprime_1532, heq := rfl },
  { C := 125067215, D := 65691648, P := 310983913, Q := 296033920, lo := 1922711, hi := 3845419, k := 20228688025, N0 := 1512735614579001229350499892246375, pe := [(5, 3), (7, 1), (13, 1), (17, 1), (23, 1), (463, 1), (4603, 1), (230479, 1), (692439034396861, 1)], hprime := hprime_1533, heq := rfl },
  { C := 125067215, D := 65691648, P := 1025825243, Q := 976510080, lo := 19238078, hi := 38476153, k := 6668915435, N0 := 16460148319697057759289130604326165, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (9421, 1), (1085967647, 1), (21962540773039409, 1)], hprime := hprime_1534, heq := rfl },
  { C := 125067215, D := 65691648, P := 6724851227, Q := 6401566080, lo := 1925052, hi := 3850101, k := 436901976875, N0 := 707379623641183240377487968947725525, pe := [(5, 2), (7, 2), (13, 1), (23, 1), (71, 1), (104977703939, 1), (259113386377863659, 1)], hprime := hprime_1535, heq := rfl },
  { C := 125067215, D := 65691648, P := 181909515163, Q := 173164541760, lo := 1927503, hi := 3855002, k := 11803321759915, N0 := 517604467552624675007423187337661843285, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (89, 1), (6379, 1), (14336146676490075786055059013, 1)], hprime := hprime_1536, heq := rfl },
  { C := 125067215, D := 65691648, P := 181902695879, Q := 173158050240, lo := 1928809, hi := 3857615, k := 11794886284055, N0 := 517565660981776612025137402493319130345, pe := [(5, 1), (7, 1), (23, 1), (410913718521528463, 1), (1564656229067825083, 1)], hprime := hprime_1537, heq := rfl },
  { C := 125067215, D := 65691648, P := 125533358963, Q := 119498568000, lo := 1929705, hi := 3859406, k := 8136022429955, N0 := 246493506234071970083376334029727330045, pe := [(5, 1), (7, 1), (89, 1), (590237099, 1), (134066702656007052275356517, 1)], hprime := hprime_1538, heq := rfl },
  { C := 125067215, D := 65691648, P := 172457987539, Q := 164167295040, lo := 193005927, hi := 386011850, k := 111752217955, N0 := 465214870242648534729659467637666380445, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (255737429677921, 1), (61074748576420031237, 1)], hprime := hprime_1539, heq := rfl },
  { C := 125067215, D := 65691648, P := 181892466953, Q := 173148312960, lo := 1930772, hi := 3861540, k := 11782233070265, N0 := 517507453853226331043420264942049092935, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (37815670723655559447820260499967051, 1)], hprime := hprime_1540, heq := rfl },
  { C := 125067215, D := 65691648, P := 125526511471, Q := 119492049600, lo := 1932479, hi := 3864954, k := 8123899958335, N0 := 246466615727836707376949716600299465665, pe := [(5, 1), (7, 1), (22041106200391, 1), (319489559302822096700509, 1)], hprime := hprime_1541, heq := rfl },
  { C := 125067215, D := 65691648, P := 10415671529, Q := 9914956800, lo := 1933893, hi := 3867782, k := 673594791065, N0 := 1696921427173203828139180651299416935, pe := [(5, 1), (7, 1), (1709, 1), (289987, 1), (97830235148887485108000427, 1)], hprime := hprime_1542, heq := rfl },
  { C := 125067215, D := 65691648, P := 181872009101, Q := 173128838400, lo := 1934710, hi := 3869417, k := 11756926642685, N0 := 517391049415924297650147532814387533315, pe := [(5, 1), (7, 1), (23, 1), (1925557, 1), (67725269, 1), (4928513077501968488351, 1)], hprime := hprime_1543, heq := rfl },
  { C := 125067215, D := 65691648, P := 15143188009, Q := 14415206400, lo := 1934849, hi := 3869695, k := 978845269465, N0 := 3586920996568908584983659681415594535, pe := [(5, 1), (7, 1), (41, 1), (6324107, 1), (395248928155143174888745423, 1)], hprime := hprime_1544, heq := rfl },
  { C := 125067215, D := 65691648, P := 86255178727, Q := 82108615680, lo := 1934902, hi := 3869801, k := 5575322545975, N0 := 116374423184933208848910777155173044425, pe := [(5, 2), (7, 2), (13, 1), (13839673636087237, 1), (528022284276351233, 1)], hprime := hprime_1545, heq := rfl },
  { C := 125067215, D := 65691648, P := 31676845303, Q := 30154037760, lo := 1935780, hi := 3871556, k := 2046585215815, N0 := 15695350908129164474013070553172403385, pe := [(5, 1), (7, 1), (23, 1), (113, 1), (509, 1), (12473, 1), (27177405939541787014910977, 1)], hprime := hprime_1546, heq := rfl },
  { C := 125067215, D := 65691648, P := 50724512389, Q := 48286022400, lo := 1935960, hi := 3871916, k := 3276916603765, N0 := 40246020515824184382593496479316100235, pe := [(5, 1), (7, 1), (19, 1), (956647079747, 1), (63262965919206762004097, 1)], hprime := hprime_1547, heq := rfl },
  { C := 125067215, D := 65691648, P := 6725825443, Q := 6402493440, lo := 1938056, hi := 3876108, k := 434033426995, N0 := 707584589416317429925207117527481805, pe := [(5, 1), (7, 1), (23, 1), (29, 2), (431, 1), (927534020333, 1), (2614444167360107, 1)], hprime := hprime_1548, heq := rfl },
  { C := 125067215, D := 65691648, P := 181851551249, Q := 173109363840, lo := 1938665, hi := 3877328, k := 11731620215105, N0 := 517274658071686969017090191319897327295, pe := [(5, 1), (7, 1), (23, 1), (1823, 1), (352483387271467050774329523936653, 1)], hprime := hprime_1549, heq := rfl },
  { C := 125067215, D := 65691648, P := 181841322323, Q := 173099626560, lo := 1940649, hi := 3881296, k := 11718967001315, N0 := 517216467309467568985642292060091481885, pe := [(5, 1), (7, 1), (23, 1), (642504928334742321721294772745455257, 1)], hprime := hprime_1550, heq := rfl },
  { C := 125067215, D := 65691648, P := 43375034347, Q := 41289857280, lo := 1941236, hi := 3882469, k := 2794507361275, N0 := 29428413199206604399204072826968581125, pe := [(5, 3), (7, 3), (263, 1), (1571, 1), (679639, 1), (22814203, 1), (107138900437423, 1)], hprime := hprime_1551, heq := rfl },
  { C := 125067215, D := 65691648, P := 181837912681, Q := 173096380800, lo := 1941312, hi := 3882620, k := 11714749263385, N0 := 517197071116120252572949402897554608615, pe := [(5, 1), (7, 1), (23, 1), (8101, 1), (404533, 1), (196050335149264324518519971, 1)], hprime := hprime_1552, heq := rfl },
  { C := 125067215, D := 65691648, P := 181831093397, Q := 173089889280, lo := 1942638, hi := 3885272, k := 11706313787525, N0 := 517158279820514345144248240458578474875, pe := [(5, 3), (7, 1), (23, 1), (3932066041, 1), (6535318980312816906220399, 1)], hprime := hprime_1553, heq := rfl },
  { C := 125067215, D := 65691648, P := 125495697757, Q := 119462716800, lo := 1945065, hi := 3890127, k := 8069348836045, N0 := 246345626602066134807581042002854427955, pe := [(5, 1), (7, 1), (41, 1), (109, 1), (821851, 1), (1916343551632318444778644727, 1)], hprime := hprime_1554, heq := rfl },
  { C := 125067215, D := 65691648, P := 181817454829, Q := 173076906240, lo := 1945295, hi := 3890588, k := 11689442835805, N0 := 517080701593657431873584379125016658595, pe := [(5, 1), (7, 1), (23, 1), (22483, 1), (219525899, 1), (130143482620241142133687, 1)], hprime := hprime_1555, heq := rfl },
  { C := 125067215, D := 65691648, P := 86241399119, Q := 82095498240, lo := 1946922, hi := 3893841, k := 5540016615455, N0 := 116337243229476210561571070353110142945, pe := [(5, 1), (7, 1), (599, 1), (6678993413, 1), (830831370962121529169321, 1)], hprime := hprime_1556, heq := rfl },
  { C := 125067215, D := 65691648, P := 181796996977, Q := 173057431680, lo := 1949297, hi := 3898590, k := 11664136408225, N0 := 516964345164259315934434745985650062175, pe := [(5, 2), (7, 1), (23, 1), (167, 1), (173, 1), (229, 1), (19413178583841585518319902353, 1)], hprime := hprime_1557, heq := rfl },
  { C := 125067215, D := 65691648, P := 125485426519, Q := 119452939200, lo := 1949299, hi := 3898594, k := 8051165128615, N0 := 246305303494307983809143400349759543385, pe := [(5, 1), (7, 1), (19, 1), (127, 1), (907651351, 1), (3213137705951784182911897, 1)], hprime := hprime_1558, heq := rfl },
  { C := 125067215, D := 65691648, P := 181779948767, Q := 173041202880, lo := 1952644, hi := 3905285, k := 11643047718575, N0 := 516867391474740868788085697325406015825, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (53, 1), (587, 1), (6469, 1), (197807, 1), (248128767636408926737, 1)], hprime := hprime_1559, heq := rfl },
  { C := 125067215, D := 65691648, P := 22583732053, Q := 21498059520, lo := 1954436, hi := 3908870, k := 1445166835525, N0 := 7977716615408649582935999457716082875, pe := [(5, 3), (7, 2), (23, 1), (56629754146645249923236908306769, 1)], hprime := hprime_1560, heq := rfl },
  { C := 125067215, D := 65691648, P := 181769719841, Q := 173031465600, lo := 1954659, hi := 3909314, k := 11630394504785, N0 := 516809223625384702087014731673650039215, pe := [(5, 1), (7, 1), (23, 1), (599, 1), (886367, 1), (1209188406645549186486759211, 1)], hprime := hprime_1561, heq := rfl },
  { C := 125067215, D := 65691648, P := 181766310199, Q := 173028219840, lo := 1955331, hi := 3910659, k := 11626176766855, N0 := 516789835069658463451114153713796455545, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (22909974237277, 1), (288882841558734101801, 1)], hprime := hprime_1562, heq := rfl },
  { C := 125067215, D := 65691648, P := 125464884043, Q := 119433384000, lo := 1957823, hi := 3915643, k := 8014797713755, N0 := 246224667180039741599295991862649966245, pe := [(5, 1), (7, 1), (11399, 1), (5373889, 1), (114843936251558021432188337, 1)], hprime := hprime_1563, heq := rfl },
  { C := 125067215, D := 65691648, P := 10412847859, Q := 9912268800, lo := 1961784, hi := 3923565, k := 663838122115, N0 := 1696001474665821009638913217569365885, pe := [(5, 1), (7, 1), (48457184990452028846826091930553311, 1)], hprime := hprime_1564, heq := rfl },
  { C := 125067215, D := 65691648, P := 50714029591, Q := 48276043200, lo := 1963017, hi := 3926032, k := 3231080428135, N0 := 40229387351553675418418137126379539865, pe := [(5, 1), (7, 1), (23, 1), (163, 1), (306591375616763902133278490465111, 1)], hprime := hprime_1565, heq := rfl },
  { C := 125067215, D := 65691648, P := 181718575211, Q := 172982779200, lo := 1964797, hi := 3929590, k := 11567128435835, N0 := 516518433477596511432467618289262732165, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (71, 1), (811, 1), (7268509, 1), (4746384171812581248259, 1)], hprime := hprime_1566, heq := rfl },
  { C := 125067215, D := 65691648, P := 12926434121, Q := 12305018880, lo := 1965795, hi := 3931588, k := 822402185465, N0 := 2613633291594677343555738972083881735, pe := [(5, 1), (7, 1), (17, 1), (4392660994276768644631494070729213, 1)], hprime := hprime_1567, heq := rfl },
  { C := 125067215, D := 65691648, P := 121373507573, Q := 115538640000, lo := 19672675, hi := 39345347, k := 771620920805, N0 := 230427753508821613387479745398439879195, pe := [(5, 1), (7, 1), (173, 1), (38055780926312405183729107415101549, 1)], hprime := hprime_1568, heq := rfl },
  { C := 125067215, D := 65691648, P := 125440917821, Q := 119410569600, lo := 1967867, hi := 3935730, k := 7972369063085, N0 := 246130608165496670884465433970953560915, pe := [(5, 1), (7, 1), (355261844389, 1), (19794704107718987483969021, 1)], hprime := hprime_1569, heq := rfl },
  { C := 125067215, D := 65691648, P := 86213839903, Q := 82069263360, lo := 1971427, hi := 3942851, k := 5469404754415, N0 := 116262901139101052030905759359481056785, pe := [(5, 1), (7, 1), (43, 1), (4231, 1), (18258354313966609690836855853447, 1)], hprime := hprime_1570, heq := rfl },
  { C := 125067215, D := 65691648, P := 173255843767, Q := 164926802880, lo := 19722008, hi := 39444013, k := 1098702893575, N0 := 469529370572650085181392481586742840825, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (167, 1), (283, 1), (547, 1), (33243277, 1), (7984613459688630451, 1)], hprime := hprime_1571, heq := rfl },
  { C := 125067215, D := 65691648, P := 7835473201, Q := 7458796800, lo := 1974447, hi := 3948891, k := 496322047585, N0 := 960323678366060681157679294626304415, pe := [(5, 1), (7, 1), (13, 1), (367, 1), (947, 1), (50385743, 1), (120526495843414196659, 1)], hprime := hprime_1572, heq := rfl },
  { C := 125067215, D := 65691648, P := 86210395001, Q := 82065984000, lo := 1974535, hi := 3949067, k := 5460578271785, N0 := 116253610048479673281198917605011488215, pe := [(5, 1), (7, 1), (13, 1), (137650613063, 1), (757083635797, 1), (2451732264043, 1)], hprime := hprime_1573, heq := rfl },
  { C := 125067215, D := 65691648, P := 66061332451, Q := 62885551680, lo := 1975797, hi := 3951591, k := 4181661043315, N0 := 68262444461392384235739568455425471885, pe := [(5, 1), (7, 1), (25037, 1), (445339, 1), (174920525313287192771813777, 1)], hprime := hprime_1574, heq := rfl },
  { C := 125067215, D := 65691648, P := 10239474521, Q := 9747225600, lo := 19769209, hi := 39538415, k := 64778648585, N0 := 1639994227736320060861462821965415415, pe := [(5, 1), (7, 1), (25214071468240951, 1), (1858366190257823819, 1)], hprime := hprime_1575, heq := rfl },
  { C := 125067215, D := 65691648, P := 10411153657, Q := 9910656000, lo := 1978916, hi := 3957828, k := 657984120745, N0 := 1695449622890036721722701384250759255, pe := [(5, 1), (7, 1), (178819, 1), (953551, 1), (19161938591, 1), (14825857237967, 1)], hprime := hprime_1576, heq := rfl },
  { C := 125067215, D := 65691648, P := 43364488081, Q := 41279817600, lo := 1979101, hi := 3958199, k := 2740375445185, N0 := 29414104118661373388112293857144938815, pe := [(5, 1), (7, 1), (596423, 1), (24581341, 1), (88368821, 1), (648677099087203, 1)], hprime := hprime_1577, heq := rfl },
  { C := 125067215, D := 65691648, P := 86203505197, Q := 82059425280, lo := 1980781, hi := 3961558, k := 5442925306525, N0 := 116235028981020593159536115509228395875, pe := [(5, 3), (7, 1), (19, 1), (2240022862859897, 1), (3121209522683785067, 1)], hprime := hprime_1578, heq := rfl },
  { C := 125067215, D := 65691648, P := 125410104107, Q := 119381236800, lo := 1980938, hi := 3961872, k := 7917817940795, N0 := 246009701550126596540329049532510123205, pe := [(5, 1), (7, 1), (10220033, 1), (687752046956981719950915589111, 1)], hprime := hprime_1579, heq := rfl },
  { C := 125067215, D := 65691648, P := 181636743803, Q := 172904880960, lo := 1981250, hi := 3962497, k := 11465902725515, N0 := 516053339450976568267992315105470637685, pe := [(5, 1), (7, 1), (23, 1), (641060049007424308407443869696236817, 1)], hprime := hprime_1580, heq := rfl },
  { C := 125067215, D := 65691648, P := 50707041059, Q := 48269390400, lo := 1981487, hi := 3962970, k := 3200522977715, N0 := 40218300485288453548005678132618526285, pe := [(5, 1), (7, 1), (29, 1), (139, 1), (285064326365584247425351228923121, 1)], hprime := hprime_1581, heq := rfl },
  { C := 125067215, D := 65691648, P := 181633334161, Q := 172901635200, lo := 1981942, hi := 3963881, k := 11461684987585, N0 := 516033965079403759788991743664886020415, pe := [(5, 1), (7, 1), (23, 1), (137999, 1), (74803047384859, 1), (62099367537998983, 1)], hprime := hprime_1582, heq := rfl },
  { C := 125067215, D := 65691648, P := 2151136873, Q := 2047724800, lo := 1982074, hi := 3964146, k := 135735022105, N0 := 72380781275406164397490950953233895, pe := [(5, 1), (17, 1), (59, 1), (71, 1), (199, 1), (277, 1), (613, 1), (1123, 1), (4421, 1), (5717, 1), (10903, 1), (19439549, 1)], hprime := hprime_1583, heq := rfl },
  { C := 125067215, D := 65691648, P := 181626514877, Q := 172895143680, lo := 1983327, hi := 3966651, k := 11453249511725, N0 := 515995217427346868227675216669814398675, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (80687, 1), (54787088954280514266184547849, 1)], hprime := hprime_1584, heq := rfl },
  { C := 125067215, D := 65691648, P := 181616285951, Q := 172885406400, lo := 1985409, hi := 3970815, k := 11440596297935, N0 := 515937098676983344377411965892450998065, pe := [(5, 1), (7, 1), (23, 1), (640915650530414092394300578748386333, 1)], hprime := hprime_1585, heq := rfl },
  { C := 125067215, D := 65691648, P := 6587363113, Q := 6270687360, lo := 1986144, hi := 3972285, k := 414805698265, N0 := 678750846066647398600754537022576935, pe := [(5, 1), (7, 1), (131, 1), (18983273, 1), (539817258889, 1), (14446185424063, 1)], hprime := hprime_1586, heq := rfl },
  { C := 125067215, D := 65691648, P := 7053662509, Q := 6714570240, lo := 1987774, hi := 3975546, k := 443804168605, N0 := 778245341284078822824563550878813795, pe := [(5, 1), (7, 1), (17, 1), (7494251159766367, 1), (174530494857798383, 1)], hprime := hprime_1587, heq := rfl },
  { C := 125067215, D := 65691648, P := 24114231139, Q := 22954982400, lo := 1988184, hi := 3976365, k := 1516912982515, N0 := 9095655758810963072691535670001321485, pe := [(5, 1), (7, 1), (43, 1), (269, 1), (181247051, 1), (123957921751058859540163, 1)], hprime := hprime_1588, heq := rfl },
  { C := 125067215, D := 65691648, P := 15497773147, Q := 14752745280, lo := 1990541, hi := 3981079, k := 973737767275, N0 := 3756866609040754753435778527418175125, pe := [(5, 3), (7, 1), (13, 1), (31, 1), (199, 1), (3257, 1), (205818736157, 1), (79865080569031, 1)], hprime := hprime_1589, heq := rfl },
  { C := 125067215, D := 65691648, P := 14646265303, Q := 13942172160, lo := 1990658, hi := 3981312, k := 920182898215, N0 := 3355374268458257341623945107493568985, pe := [(5, 1), (7, 1), (53, 1), (61, 1), (1069, 1), (514639, 1), (2697661, 1), (19980182355090437, 1)], hprime := hprime_1590, heq := rfl },
  { C := 125067215, D := 65691648, P := 50703546793, Q := 48266064000, lo := 1990854, hi := 3981705, k := 3185244252505, N0 := 40212757625130377844510782808197027495, pe := [(5, 1), (7, 2), (47, 2), (5149081020169753, 1), (14430199341496963, 1)], hprime := hprime_1591, heq := rfl },
  { C := 125067215, D := 65691648, P := 66050934277, Q := 62875653120, lo := 1992052, hi := 3984101, k := 4146885854965, N0 := 68240956604707735410327119031248058635, pe := [(5, 1), (7, 1), (29, 1), (53, 1), (337, 1), (734401, 1), (5125544800596808351723369, 1)], hprime := hprime_1592, heq := rfl },
  { C := 125067215, D := 65691648, P := 125382714139, Q := 119355163200, lo := 1992709, hi := 3985414, k := 7869328054315, N0 := 245902253939607569920278022168614217685, pe := [(5, 1), (7, 1), (13, 1), (59, 1), (223, 1), (719, 1), (9539, 1), (28621, 1), (53263667, 1), (3928679789173, 1)], hprime := hprime_1593, heq := rfl },
  { C := 125067215, D := 65691648, P := 181565141321, Q := 172836720000, lo := 1995887, hi := 3991771, k := 11377330228985, N0 := 515646554024158367976903426880026571015, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (13628823946720189453598610463328309, 1)], hprime := hprime_1594, heq := rfl },
  { C := 125067215, D := 65691648, P := 125372442901, Q := 119345385600, lo := 1997160, hi := 3994318, k := 7851144346885, N0 := 245861967136425638140942588185480037115, pe := [(5, 1), (7, 1), (17, 1), (113, 1), (2927, 1), (55912179953771, 1), (22344302135741077, 1)], hprime := hprime_1595, heq := rfl },
  { C := 125067215, D := 65691648, P := 18217824749, Q := 17342035200, lo := 2000033, hi := 4000062, k := 1139208515165, N0 := 5191348867567473571724488131808956835, pe := [(5, 1), (7, 1), (103, 1), (3499, 1), (411557957916050004516803741573, 1)], hprime := hprime_1596, heq := rfl },
  { C := 125067215, D := 65691648, P := 181541273827, Q := 172813999680, lo := 2000817, hi := 4001630, k := 11347806063475, N0 := 515510994524117330838237916417400566925, pe := [(5, 2), (7, 1), (23, 1), (37, 1), (233, 1), (1889, 1), (2083, 1), (3775662568811090443912291, 1)], hprime := hprime_1597, heq := rfl },
  { C := 125067215, D := 65691648, P := 86179390883, Q := 82036469760, lo := 2002963, hi := 4005923, k := 5381139928115, N0 := 116170006939642425200100563012126043085, pe := [(5, 1), (7, 1), (50250401, 1), (613271257, 1), (6515979991, 1), (16529285713, 1)], hprime := hprime_1598, heq := rfl },
  { C := 125067215, D := 65691648, P := 7719297263, Q := 7348205760, lo := 2002993, hi := 4005984, k := 481994452415, N0 := 932057501252618881653141289471070785, pe := [(5, 1), (7, 1), (26630214321503396618661179699173451, 1)], hprime := hprime_1599, heq := rfl }]
