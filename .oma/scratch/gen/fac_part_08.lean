-- fac_part_08.lean (t387): gap-table entries 3200..3599 (400 entries).
-- hprime_3200.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_3200 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1741, 1), (1109161, 1), (12344291, 1), (117970237730911381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP1741
  · exact FacP6.primeP1109161
  · exact FacP8.primeP12344291
  · exact FacP20.primeP117970237730911381

private theorem hprime_3201 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (22880591409859, 1), (7545866201837133100613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP22880591409859
  · exact FacP24.primeP7545866201837133100613

private theorem hprime_3202 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8582793750483895712529911529449044861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8582793750483895712529911529449044861

private theorem hprime_3203 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (71, 1), (877, 1), (59809, 1), (106121, 1), (3625487, 1), (46341349411961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP877
  · exact FacP2.primeP59809
  · exact FacP3.primeP106121
  · exact FacP7.primeP3625487
  · exact FacP17.primeP46341349411961

private theorem hprime_3204 : ∀ q e, (q, e) ∈ [(19, 1), (23, 1), (2677, 1), (10579606870302034475790622033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP2677
  · exact FacP27.primeP10579606870302034475790622033

private theorem hprime_3205 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (20809, 1), (644411, 1), (647119117, 1), (6066192656342437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP1.primeP20809
  · exact FacP5.primeP644411
  · exact FacP11.primeP647119117
  · exact FacP19.primeP6066192656342437

private theorem hprime_3206 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1993, 1), (116593, 1), (203117, 1), (8492591, 1), (51043497645541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP1993
  · exact FacP3.primeP116593
  · exact FacP4.primeP203117
  · exact FacP7.primeP8492591
  · exact FacP17.primeP51043497645541

private theorem hprime_3207 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11033993231, 1), (1709306037799, 1), (45758032784501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP11033993231
  · exact FacP15.primeP1709306037799
  · exact FacP17.primeP45758032784501

private theorem hprime_3208 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6257, 1), (634230437607617, 1), (217410325190151967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6257
  · exact FacP18.primeP634230437607617
  · exact FacP20.primeP217410325190151967

private theorem hprime_3209 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (10337, 1), (21559, 1), (3870918712811143160290810849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP10337
  · exact FacP1.primeP21559
  · exact FacP27.primeP3870918712811143160290810849

private theorem hprime_3210 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3920152919, 1), (62589668527, 1), (34962976435792417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP3920152919
  · exact FacP14.primeP62589668527
  · exact FacP20.primeP34962976435792417

private theorem hprime_3211 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (43, 2), (229, 1), (10195411, 1), (8686842182798439004769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP229
  · exact FacP8.primeP10195411
  · exact FacP24.primeP8686842182798439004769

private theorem hprime_3212 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (4127, 1), (5648285610473161093145104104217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP4127
  · exact FacP29.primeP5648285610473161093145104104217

private theorem hprime_3213 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (66930828885241, 1), (128157764716045789185133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP66930828885241
  · exact FacP25.primeP128157764716045789185133

private theorem hprime_3214 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (37, 1), (29089531, 1), (67148720345538030076099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP37
  · exact FacP9.primeP29089531
  · exact FacP24.primeP67148720345538030076099

private theorem hprime_3215 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (2801, 1), (59253226206058631363059806146297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP2801
  · exact FacP29.primeP59253226206058631363059806146297

private theorem hprime_3216 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (16091, 1), (82090194569, 1), (51124454540651460547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP1.primeP16091
  · exact FacP14.primeP82090194569
  · exact FacP22.primeP51124454540651460547

private theorem hprime_3217 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (919, 1), (108707, 1), (24788095489387, 1), (43797611119001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP919
  · exact FacP3.primeP108707
  · exact FacP17.primeP24788095489387
  · exact FacP17.primeP43797611119001

private theorem hprime_3218 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (797214825886319, 1), (83183521506211092821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP18.primeP797214825886319
  · exact FacP22.primeP83183521506211092821

private theorem hprime_3219 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (364534387603, 1), (2364849230221495584628091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP364534387603
  · exact FacP25.primeP2364849230221495584628091

private theorem hprime_3220 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (525353, 1), (259752271875979, 1), (62839359965930627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP525353
  · exact FacP18.primeP259752271875979
  · exact FacP20.primeP62839359965930627

private theorem hprime_3221 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (811, 1), (212580282891057366763888746338531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP811
  · exact FacP29.primeP212580282891057366763888746338531

private theorem hprime_3222 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (4733, 1), (64332703, 1), (396703257292551841187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP4733
  · exact FacP9.primeP64332703
  · exact FacP23.primeP396703257292551841187

private theorem hprime_3223 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53521214609600034242030888773081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP29.primeP53521214609600034242030888773081

private theorem hprime_3224 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4007, 1), (13327291159814879866932514437317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4007
  · exact FacP29.primeP13327291159814879866932514437317

private theorem hprime_3225 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2111, 1), (1164571, 1), (55776053, 1), (62528200897346523379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2111
  · exact FacP6.primeP1164571
  · exact FacP9.primeP55776053
  · exact FacP22.primeP62528200897346523379

private theorem hprime_3226 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (173, 1), (701, 1), (845870480525565995928182514901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP173
  · exact FacP0.primeP701
  · exact FacP28.primeP845870480525565995928182514901

private theorem hprime_3227 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (397, 1), (173582533, 1), (251449481, 1), (494776624239766873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP397
  · exact FacP10.primeP173582533
  · exact FacP10.primeP251449481
  · exact FacP21.primeP494776624239766873

private theorem hprime_3228 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (89, 2), (1511, 1), (139883, 1), (20170643, 1), (392582289634559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP1511
  · exact FacP3.primeP139883
  · exact FacP8.primeP20170643
  · exact FacP18.primeP392582289634559

private theorem hprime_3229 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (593, 1), (5563336467817, 1), (9820697706527550749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP593
  · exact FacP16.primeP5563336467817
  · exact FacP22.primeP9820697706527550749

private theorem hprime_3230 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1451, 1), (35162737, 1), (4441494439, 1), (760420275025843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1451
  · exact FacP9.primeP35162737
  · exact FacP12.primeP4441494439
  · exact FacP18.primeP760420275025843

private theorem hprime_3231 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (31693140446951, 1), (35847033368663913029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP17.primeP31693140446951
  · exact FacP22.primeP35847033368663913029

private theorem hprime_3232 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (103, 1), (13373639, 1), (13945216379, 1), (6605070629790701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP103
  · exact FacP8.primeP13373639
  · exact FacP13.primeP13945216379
  · exact FacP19.primeP6605070629790701

private theorem hprime_3233 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (619, 1), (380153434394472267979279640008813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP619
  · exact FacP29.primeP380153434394472267979279640008813

private theorem hprime_3234 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (16217, 1), (1758248747, 1), (5557264841, 1), (5436163573843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP16217
  · exact FacP11.primeP1758248747
  · exact FacP12.primeP5557264841
  · exact FacP16.primeP5436163573843

private theorem hprime_3235 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10781, 1), (11764604993, 1), (67575802843874981749673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10781
  · exact FacP13.primeP11764604993
  · exact FacP24.primeP67575802843874981749673

private theorem hprime_3236 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (162409627, 1), (5303524049199336169980085327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP162409627
  · exact FacP27.primeP5303524049199336169980085327

private theorem hprime_3237 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (137, 1), (389, 1), (587, 1), (3031632515473972966270579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP137
  · exact FacP0.primeP389
  · exact FacP0.primeP587
  · exact FacP25.primeP3031632515473972966270579

private theorem hprime_3238 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (733, 1), (11428051, 1), (17801223469, 1), (140871862934681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP733
  · exact FacP8.primeP11428051
  · exact FacP13.primeP17801223469
  · exact FacP18.primeP140871862934681

private theorem hprime_3239 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (233609863, 1), (160288008609588343808219197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP233609863
  · exact FacP26.primeP160288008609588343808219197

private theorem hprime_3240 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (170141, 1), (1726640333403526731678495079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP170141
  · exact FacP27.primeP1726640333403526731678495079

private theorem hprime_3241 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (861064404210059781173103550749075689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP861064404210059781173103550749075689

private theorem hprime_3242 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 1), (1479718937251, 1), (208545710445470588087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP15.primeP1479718937251
  · exact FacP23.primeP208545710445470588087

private theorem hprime_3243 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (137, 1), (487, 1), (751, 1), (1069, 1), (15607, 1), (395293, 1), (2641509749947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP137
  · exact FacP0.primeP487
  · exact FacP0.primeP751
  · exact FacP0.primeP1069
  · exact FacP1.primeP15607
  · exact FacP5.primeP395293
  · exact FacP16.primeP2641509749947

private theorem hprime_3244 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (3701, 1), (362728067483, 1), (25647238544899685761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3701
  · exact FacP15.primeP362728067483
  · exact FacP22.primeP25647238544899685761

private theorem hprime_3245 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (169928569, 1), (1209168119569, 1), (24784763978231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP10.primeP169928569
  · exact FacP15.primeP1209168119569
  · exact FacP17.primeP24784763978231

private theorem hprime_3246 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (277, 1), (70157, 1), (387820469, 1), (1007591861, 1), (9920586043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP277
  · exact FacP3.primeP70157
  · exact FacP10.primeP387820469
  · exact FacP11.primeP1007591861
  · exact FacP13.primeP9920586043

private theorem hprime_3247 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (571, 1), (883, 1), (1706700852525052451061786202513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP571
  · exact FacP0.primeP883
  · exact FacP28.primeP1706700852525052451061786202513

private theorem hprime_3248 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (827, 1), (20128783, 1), (1396970531596728834360191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP827
  · exact FacP8.primeP20128783
  · exact FacP25.primeP1396970531596728834360191

private theorem hprime_3249 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (172067864759085542595030248889103673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP172067864759085542595030248889103673

private theorem hprime_3250 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (586121, 1), (310868941290378529151384755213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP5.primeP586121
  · exact FacP28.primeP310868941290378529151384755213

private theorem hprime_3251 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (860227800070201814584257495495365669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP860227800070201814584257495495365669

private theorem hprime_3252 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (557, 1), (619, 1), (1977259, 1), (5279303, 1), (30643243185383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP557
  · exact FacP0.primeP619
  · exact FacP6.primeP1977259
  · exact FacP7.primeP5279303
  · exact FacP17.primeP30643243185383

private theorem hprime_3253 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (863, 1), (20867447, 1), (292845863, 1), (22706784320542603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP863
  · exact FacP8.primeP20867447
  · exact FacP10.primeP292845863
  · exact FacP20.primeP22706784320542603

private theorem hprime_3254 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (1101307, 1), (185228497, 1), (1702639579, 1), (99048996689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1101307
  · exact FacP10.primeP185228497
  · exact FacP11.primeP1702639579
  · exact FacP14.primeP99048996689

private theorem hprime_3255 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (541728841121210696078745177293496991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP541728841121210696078745177293496991

private theorem hprime_3256 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (2099, 1), (76883, 1), (75056045033401167836188489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP2099
  · exact FacP3.primeP76883
  · exact FacP26.primeP75056045033401167836188489

private theorem hprime_3257 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (61, 1), (338391151697089, 1), (2375199891449053901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP61
  · exact FacP18.primeP338391151697089
  · exact FacP21.primeP2375199891449053901

private theorem hprime_3258 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (67, 1), (121875460339, 1), (1620146178585536037299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP14.primeP121875460339
  · exact FacP23.primeP1620146178585536037299

private theorem hprime_3259 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (1681717, 1), (35631571369, 1), (11548036072068707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP6.primeP1681717
  · exact FacP13.primeP35631571369
  · exact FacP19.primeP11548036072068707

private theorem hprime_3260 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8269, 1), (36713, 1), (175781913780226892011423141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8269
  · exact FacP2.primeP36713
  · exact FacP26.primeP175781913780226892011423141

private theorem hprime_3261 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8560755217272064165796306431656536693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8560755217272064165796306431656536693

private theorem hprime_3262 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (3331, 1), (7057, 1), (214684871747700526370643979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP3331
  · exact FacP0.primeP7057
  · exact FacP26.primeP214684871747700526370643979

private theorem hprime_3263 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (704647, 1), (4254435883141, 1), (2236431610053105659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP704647
  · exact FacP16.primeP4254435883141
  · exact FacP21.primeP2236431610053105659

private theorem hprime_3264 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (163927, 1), (301079, 1), (5279341, 1), (3299295747898029713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP163927
  · exact FacP4.primeP301079
  · exact FacP7.primeP5279341
  · exact FacP21.primeP3299295747898029713

private theorem hprime_3265 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (233, 1), (311, 1), (3319, 1), (80923, 1), (8833896286415660301313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP0.primeP311
  · exact FacP0.primeP3319
  · exact FacP3.primeP80923
  · exact FacP24.primeP8833896286415660301313

private theorem hprime_3266 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (293, 1), (61519, 1), (349903, 1), (136290355026574520145527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP2.primeP61519
  · exact FacP4.primeP349903
  · exact FacP25.primeP136290355026574520145527

private theorem hprime_3267 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (27529, 1), (386992062061829931815851661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP1.primeP27529
  · exact FacP27.primeP386992062061829931815851661

private theorem hprime_3268 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (99523, 1), (4133964371, 1), (20799360362715629084237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP99523
  · exact FacP12.primeP4133964371
  · exact FacP24.primeP20799360362715629084237

private theorem hprime_3269 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (21139, 1), (21797195227, 1), (103770888383, 1), (178960872613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP21139
  · exact FacP13.primeP21797195227
  · exact FacP14.primeP103770888383
  · exact FacP14.primeP178960872613

private theorem hprime_3270 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (14767, 1), (68501, 1), (121691989, 1), (6979321097833455781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP14767
  · exact FacP3.primeP68501
  · exact FacP10.primeP121691989
  · exact FacP22.primeP6979321097833455781

private theorem hprime_3271 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (584647937749, 1), (315733096698599709419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP15.primeP584647937749
  · exact FacP23.primeP315733096698599709419

private theorem hprime_3272 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (619, 1), (10091, 1), (39791, 1), (1583837, 1), (21602102349781139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP619
  · exact FacP1.primeP10091
  · exact FacP2.primeP39791
  · exact FacP6.primeP1583837
  · exact FacP20.primeP21602102349781139

private theorem hprime_3273 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (549753442739, 1), (915319759517014486238741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP15.primeP549753442739
  · exact FacP25.primeP915319759517014486238741

private theorem hprime_3274 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37, 1), (43, 1), (47, 1), (557, 1), (4715189, 1), (350358721, 1), (300619423967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP0.primeP43
  · exact FacP0.primeP47
  · exact FacP0.primeP557
  · exact FacP7.primeP4715189
  · exact FacP10.primeP350358721
  · exact FacP15.primeP300619423967

private theorem hprime_3275 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (23, 1), (2334061867, 1), (1019139180477772351975739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP12.primeP2334061867
  · exact FacP25.primeP1019139180477772351975739

private theorem hprime_3276 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 2), (3366823, 1), (3134772811, 1), (141491609231043959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP3366823
  · exact FacP12.primeP3134772811
  · exact FacP20.primeP141491609231043959

private theorem hprime_3277 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7649, 1), (26591, 1), (6092421845508502242455549717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7649
  · exact FacP1.primeP26591
  · exact FacP27.primeP6092421845508502242455549717

private theorem hprime_3278 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37, 1), (17780221210296220789694554864656973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP30.primeP17780221210296220789694554864656973

private theorem hprime_3279 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (1123, 1), (1302928739298859, 1), (8756344928233261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP1123
  · exact FacP19.primeP1302928739298859
  · exact FacP19.primeP8756344928233261

private theorem hprime_3280 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3559, 1), (37334388593, 1), (64354765178964343336553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3559
  · exact FacP13.primeP37334388593
  · exact FacP24.primeP64354765178964343336553

private theorem hprime_3281 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1712220809753263, 1), (226873096733433803161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP1712220809753263
  · exact FacP23.primeP226873096733433803161

private theorem hprime_3282 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (307765717023807739270224181481664673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP307765717023807739270224181481664673

private theorem hprime_3283 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (895790843825720023238868738577013909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP895790843825720023238868738577013909

private theorem hprime_3284 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (182020123515453961, 1), (6806945151150341569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP182020123515453961
  · exact FacP22.primeP6806945151150341569

private theorem hprime_3285 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1061, 1), (3286809684591607, 1), (5849835109254641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1061
  · exact FacP19.primeP3286809684591607
  · exact FacP19.primeP5849835109254641

private theorem hprime_3286 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (97, 1), (547, 1), (6997, 1), (15767, 1), (104347, 1), (41749657, 1), (634933757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP97
  · exact FacP0.primeP547
  · exact FacP0.primeP6997
  · exact FacP1.primeP15767
  · exact FacP3.primeP104347
  · exact FacP9.primeP41749657
  · exact FacP11.primeP634933757

private theorem hprime_3287 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (88951, 1), (102539, 1), (11004691, 1), (28139411, 1), (190995368177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP88951
  · exact FacP3.primeP102539
  · exact FacP8.primeP11004691
  · exact FacP8.primeP28139411
  · exact FacP14.primeP190995368177

private theorem hprime_3288 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (245621809, 1), (983892061, 1), (681577726188444313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP245621809
  · exact FacP11.primeP983892061
  · exact FacP21.primeP681577726188444313

private theorem hprime_3289 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (359, 1), (236021, 1), (1224577, 1), (116465463892123103873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP359
  · exact FacP4.primeP236021
  · exact FacP6.primeP1224577
  · exact FacP23.primeP116465463892123103873

private theorem hprime_3290 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (910066293202234987009229662810493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP910066293202234987009229662810493

private theorem hprime_3291 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (307, 1), (438865947491, 1), (3339207246654899170891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP307
  · exact FacP15.primeP438865947491
  · exact FacP24.primeP3339207246654899170891

private theorem hprime_3292 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (257, 1), (9900565357, 1), (46296347108632511609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP257
  · exact FacP13.primeP9900565357
  · exact FacP22.primeP46296347108632511609

private theorem hprime_3293 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (19946986682607574330797996689636363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP30.primeP19946986682607574330797996689636363

private theorem hprime_3294 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (47, 1), (7496369, 1), (1865995353398412371673673769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP7.primeP7496369
  · exact FacP27.primeP1865995353398412371673673769

private theorem hprime_3295 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (170780339, 1), (10946427363869, 1), (458738298285829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP170780339
  · exact FacP16.primeP10946427363869
  · exact FacP18.primeP458738298285829

private theorem hprime_3296 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (206419, 1), (1728021390365029, 1), (23958572068728553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP206419
  · exact FacP19.primeP1728021390365029
  · exact FacP20.primeP23958572068728553

private theorem hprime_3297 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53849, 1), (8217145427, 1), (2024136503266046160109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP53849
  · exact FacP13.primeP8217145427
  · exact FacP23.primeP2024136503266046160109

private theorem hprime_3298 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7402383119716337, 1), (50192498406175461419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP7402383119716337
  · exact FacP22.primeP50192498406175461419

private theorem hprime_3299 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (2940521, 1), (1329158147, 1), (2580897839803386601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP7.primeP2940521
  · exact FacP11.primeP1329158147
  · exact FacP21.primeP2580897839803386601

private theorem hprime_3300 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (14717939, 1), (355371995080749156280207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP8.primeP14717939
  · exact FacP25.primeP355371995080749156280207

private theorem hprime_3301 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (71, 1), (125856546977659, 1), (3940430371862145299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP18.primeP125856546977659
  · exact FacP21.primeP3940430371862145299

private theorem hprime_3302 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (347, 1), (22699, 1), (3158851, 1), (34456324259333745742933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP347
  · exact FacP1.primeP22699
  · exact FacP7.primeP3158851
  · exact FacP24.primeP34456324259333745742933

private theorem hprime_3303 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (68190077133698764520967491719909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP29.primeP68190077133698764520967491719909

private theorem hprime_3304 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1831, 1), (15269, 1), (3542593, 1), (8655093971100790934431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1831
  · exact FacP1.primeP15269
  · exact FacP7.primeP3542593
  · exact FacP24.primeP8655093971100790934431

private theorem hprime_3305 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (59, 1), (431, 1), (1049, 1), (29469851393, 1), (54334496532037933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP59
  · exact FacP0.primeP431
  · exact FacP0.primeP1049
  · exact FacP13.primeP29469851393
  · exact FacP20.primeP54334496532037933

private theorem hprime_3306 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (137, 1), (15454189, 1), (29794187, 1), (60029435985576727529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP137
  · exact FacP8.primeP15454189
  · exact FacP9.primeP29794187
  · exact FacP22.primeP60029435985576727529

private theorem hprime_3307 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (43, 1), (134125625818062564392992463020267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP29.primeP134125625818062564392992463020267

private theorem hprime_3308 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (23, 1), (503, 1), (54437, 1), (3637400700060852439758287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP503
  · exact FacP2.primeP54437
  · exact FacP25.primeP3637400700060852439758287

private theorem hprime_3309 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12109, 1), (525571, 1), (134669022863756072085629327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12109
  · exact FacP5.primeP525571
  · exact FacP26.primeP134669022863756072085629327

private theorem hprime_3310 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1966747883, 1), (11198656491133, 1), (387839045371523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP1966747883
  · exact FacP16.primeP11198656491133
  · exact FacP18.primeP387839045371523

private theorem hprime_3311 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (181, 1), (9091, 1), (947083, 1), (13830094874664086988709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP181
  · exact FacP0.primeP9091
  · exact FacP5.primeP947083
  · exact FacP24.primeP13830094874664086988709

private theorem hprime_3312 : ∀ q e, (q, e) ∈ [(5, 2), (7, 3), (443161, 1), (518729, 1), (570991, 1), (9212059, 1), (12780370747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP443161
  · exact FacP5.primeP518729
  · exact FacP5.primeP570991
  · exact FacP8.primeP9212059
  · exact FacP13.primeP12780370747

private theorem hprime_3313 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (24469, 1), (105378750810937, 1), (20672064749715187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP24469
  · exact FacP17.primeP105378750810937
  · exact FacP20.primeP20672064749715187

private theorem hprime_3314 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (655611233523049, 1), (56816964639698450897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP18.primeP655611233523049
  · exact FacP22.primeP56816964639698450897

private theorem hprime_3315 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (103235771, 1), (76598665303, 1), (18303479333444479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP9.primeP103235771
  · exact FacP14.primeP76598665303
  · exact FacP20.primeP18303479333444479

private theorem hprime_3316 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (41, 1), (251, 1), (71713, 1), (284479903, 1), (963437850779353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP251
  · exact FacP3.primeP71713
  · exact FacP10.primeP284479903
  · exact FacP18.primeP963437850779353

private theorem hprime_3317 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (39581, 1), (792317, 1), (4190212354649, 1), (64982107076983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP39581
  · exact FacP5.primeP792317
  · exact FacP16.primeP4190212354649
  · exact FacP17.primeP64982107076983

private theorem hprime_3318 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (21305113, 1), (40196203524137002810626815009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP21305113
  · exact FacP28.primeP40196203524137002810626815009

private theorem hprime_3319 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8537053096268498433957008055090449989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8537053096268498433957008055090449989

private theorem hprime_3320 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 1), (51047, 1), (127979767, 1), (444244909105045590383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP2.primeP51047
  · exact FacP10.primeP127979767
  · exact FacP23.primeP444244909105045590383

private theorem hprime_3321 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (101, 1), (131, 1), (2437, 1), (15459355343249, 1), (90390025233359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP131
  · exact FacP0.primeP2437
  · exact FacP17.primeP15459355343249
  · exact FacP17.primeP90390025233359

private theorem hprime_3322 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (13660284097, 1), (74024921938659249501103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP13.primeP13660284097
  · exact FacP24.primeP74024921938659249501103

private theorem hprime_3323 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (855967443883059183277738927334376407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP855967443883059183277738927334376407

private theorem hprime_3324 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (54617, 1), (975642083147880537801254649629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP54617
  · exact FacP28.primeP975642083147880537801254649629

private theorem hprime_3325 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19459875529681156750037895816986591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP19459875529681156750037895816986591

private theorem hprime_3326 : ∀ q e, (q, e) ∈ [(5, 1), (13, 2), (23, 1), (71, 1), (21383, 1), (126108432371827999266225581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP1.primeP21383
  · exact FacP26.primeP126108432371827999266225581

private theorem hprime_3327 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (67, 1), (66118379, 1), (569235196039, 1), (2703014674403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP9.primeP66118379
  · exact FacP15.primeP569235196039
  · exact FacP16.primeP2703014674403

private theorem hprime_3328 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47975359, 1), (1701815708563, 1), (10480240677782209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP47975359
  · exact FacP15.primeP1701815708563
  · exact FacP19.primeP10480240677782209

private theorem hprime_3329 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (17, 1), (19, 1), (2348081, 1), (1648980264417992995031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP6.primeP2348081
  · exact FacP23.primeP1648980264417992995031

private theorem hprime_3330 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (64816709677507, 1), (8138888295253735441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP17.primeP64816709677507
  · exact FacP22.primeP8138888295253735441

private theorem hprime_3331 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9667279, 1), (25121357, 1), (132225971, 1), (117825916774429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP9667279
  · exact FacP8.primeP25121357
  · exact FacP10.primeP132225971
  · exact FacP18.primeP117825916774429

private theorem hprime_3332 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (241, 1), (1051, 1), (6701, 1), (4153083516111873202327373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP241
  · exact FacP0.primeP1051
  · exact FacP0.primeP6701
  · exact FacP25.primeP4153083516111873202327373

private theorem hprime_3333 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (41, 1), (661, 1), (56606621, 1), (29352116001741968462303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP661
  · exact FacP9.primeP56606621
  · exact FacP24.primeP29352116001741968462303

private theorem hprime_3334 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (2693, 1), (3821, 1), (12143, 1), (5211749, 1), (11423061177133451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2693
  · exact FacP0.primeP3821
  · exact FacP1.primeP12143
  · exact FacP7.primeP5211749
  · exact FacP19.primeP11423061177133451

private theorem hprime_3335 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (35712670573709, 1), (12574010418064492827611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP17.primeP35712670573709
  · exact FacP24.primeP12574010418064492827611

private theorem hprime_3336 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (65785901091253557690327847053350273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP65785901091253557690327847053350273

private theorem hprime_3337 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10151, 1), (87151, 1), (5960547676763, 1), (408066004682197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10151
  · exact FacP3.primeP87151
  · exact FacP16.primeP5960547676763
  · exact FacP18.primeP408066004682197

private theorem hprime_3338 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (73, 1), (617, 1), (94111, 1), (1090283699168026804707179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP73
  · exact FacP0.primeP617
  · exact FacP3.primeP94111
  · exact FacP25.primeP1090283699168026804707179

private theorem hprime_3339 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (19777, 1), (458131703, 1), (94374536991113268891809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP19777
  · exact FacP11.primeP458131703
  · exact FacP24.primeP94374536991113268891809

private theorem hprime_3340 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2519981, 1), (3485441, 1), (5443741, 1), (178389028534518457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2519981
  · exact FacP7.primeP3485441
  · exact FacP7.primeP5443741
  · exact FacP20.primeP178389028534518457

private theorem hprime_3341 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13669, 1), (276718443767032390357875522367961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13669
  · exact FacP29.primeP276718443767032390357875522367961

private theorem hprime_3342 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (5481653, 1), (106525293843890726232373741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP7.primeP5481653
  · exact FacP26.primeP106525293843890726232373741

private theorem hprime_3343 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (967, 1), (18133, 1), (198571, 1), (617934491684440310843501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP967
  · exact FacP1.primeP18133
  · exact FacP4.primeP198571
  · exact FacP25.primeP617934491684440310843501

private theorem hprime_3344 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (199, 1), (186765911427078767423064279888329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP29.primeP186765911427078767423064279888329

private theorem hprime_3345 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (38808735172006936488944170328415371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP38808735172006936488944170328415371

private theorem hprime_3346 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (211, 1), (353, 1), (147142599327799, 1), (35973195330946001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP211
  · exact FacP0.primeP353
  · exact FacP18.primeP147142599327799
  · exact FacP20.primeP35973195330946001

private theorem hprime_3347 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (43, 1), (33251838740336762230601971551191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP29.primeP33251838740336762230601971551191

private theorem hprime_3348 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (421, 1), (6579919, 1), (61703106780406393100440801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP421
  · exact FacP7.primeP6579919
  · exact FacP26.primeP61703106780406393100440801

private theorem hprime_3349 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (5507, 1), (6691, 1), (508445798849, 1), (4418571690032501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP0.primeP5507
  · exact FacP0.primeP6691
  · exact FacP15.primeP508445798849
  · exact FacP19.primeP4418571690032501

private theorem hprime_3350 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (19, 1), (23, 1), (526583, 1), (378414007, 1), (694445341524188591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP5.primeP526583
  · exact FacP10.primeP378414007
  · exact FacP21.primeP694445341524188591

private theorem hprime_3351 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (48068816809301507, 1), (10433126791094539309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP20.primeP48068816809301507
  · exact FacP22.primeP10433126791094539309

private theorem hprime_3352 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (619, 1), (5077, 1), (51343, 1), (7044732841, 1), (18333241591487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP619
  · exact FacP0.primeP5077
  · exact FacP2.primeP51343
  · exact FacP12.primeP7044732841
  · exact FacP17.primeP18333241591487

private theorem hprime_3353 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (593, 1), (4053671, 1), (2302965649, 1), (1539978495096593771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP593
  · exact FacP7.primeP4053671
  · exact FacP12.primeP2302965649
  · exact FacP21.primeP1539978495096593771

private theorem hprime_3354 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (144480831312450416888381065833330491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP30.primeP144480831312450416888381065833330491

private theorem hprime_3355 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2549, 1), (8716767757861643, 1), (170171528244284257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2549
  · exact FacP19.primeP8716767757861643
  · exact FacP20.primeP170171528244284257

private theorem hprime_3356 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1637, 1), (1941357731, 1), (676814987911889994637193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1637
  · exact FacP12.primeP1941357731
  · exact FacP25.primeP676814987911889994637193

private theorem hprime_3357 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (1117, 1), (1146641898540517, 1), (214661900104017013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP1117
  · exact FacP19.primeP1146641898540517
  · exact FacP20.primeP214661900104017013

private theorem hprime_3358 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (127, 1), (1560644305693855449386505687118253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP127
  · exact FacP30.primeP1560644305693855449386505687118253

private theorem hprime_3359 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (33581, 1), (43019, 1), (4854053, 1), (121785721763131701839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP33581
  · exact FacP2.primeP43019
  · exact FacP7.primeP4854053
  · exact FacP23.primeP121785721763131701839

private theorem hprime_3360 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (59, 1), (113, 1), (129734401, 1), (791491819, 1), (48856117063363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP0.primeP113
  · exact FacP10.primeP129734401
  · exact FacP11.primeP791491819
  · exact FacP17.primeP48856117063363

private theorem hprime_3361 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (859, 1), (8975821, 1), (110746744309785046775299763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP859
  · exact FacP8.primeP8975821
  · exact FacP26.primeP110746744309785046775299763

private theorem hprime_3362 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (10771, 1), (1910559574360853945734800013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP10771
  · exact FacP27.primeP1910559574360853945734800013

private theorem hprime_3363 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (19469, 1), (14237420192179, 1), (123208586214836173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP19469
  · exact FacP17.primeP14237420192179
  · exact FacP20.primeP123208586214836173

private theorem hprime_3364 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (661, 1), (727, 1), (16005037, 1), (111003103325730123744433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP661
  · exact FacP0.primeP727
  · exact FacP8.primeP16005037
  · exact FacP25.primeP111003103325730123744433

private theorem hprime_3365 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (179, 1), (3662833, 1), (91862251816330427232160523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP179
  · exact FacP7.primeP3662833
  · exact FacP26.primeP91862251816330427232160523

private theorem hprime_3366 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (5147, 1), (11109805446919408138267502950643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP0.primeP5147
  · exact FacP29.primeP11109805446919408138267502950643

private theorem hprime_3367 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (37, 1), (43, 1), (1627, 1), (5842946311, 1), (11832307031741332973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP43
  · exact FacP0.primeP1627
  · exact FacP12.primeP5842946311
  · exact FacP22.primeP11832307031741332973

private theorem hprime_3368 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (311, 1), (6883, 1), (2530547, 1), (3390707, 1), (2020496490472079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP0.primeP6883
  · exact FacP6.primeP2530547
  · exact FacP7.primeP3390707
  · exact FacP19.primeP2020496490472079

private theorem hprime_3369 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1301, 1), (54323, 1), (634343, 1), (1710656309, 1), (111079602341027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1301
  · exact FacP2.primeP54323
  · exact FacP5.primeP634343
  · exact FacP11.primeP1710656309
  · exact FacP18.primeP111079602341027

private theorem hprime_3370 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (1015812337, 1), (64625107015752298850898619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP11.primeP1015812337
  · exact FacP26.primeP64625107015752298850898619

private theorem hprime_3371 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (293, 1), (1427599, 1), (77409413, 1), (92083009, 1), (17855287081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP293
  · exact FacP6.primeP1427599
  · exact FacP9.primeP77409413
  · exact FacP9.primeP92083009
  · exact FacP13.primeP17855287081

private theorem hprime_3372 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (11551, 1), (1040455834065052804152990275503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP1.primeP11551
  · exact FacP28.primeP1040455834065052804152990275503

private theorem hprime_3373 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (53, 1), (59, 1), (1104425769640624635169269223097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP59
  · exact FacP28.primeP1104425769640624635169269223097

private theorem hprime_3374 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (37, 1), (571, 1), (1313087, 1), (310453193, 1), (117326133460253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP571
  · exact FacP6.primeP1313087
  · exact FacP10.primeP310453193
  · exact FacP18.primeP117326133460253

private theorem hprime_3375 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (4518336689, 1), (89933012057265486651587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP12.primeP4518336689
  · exact FacP24.primeP89933012057265486651587

private theorem hprime_3376 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8275997, 1), (2016976459, 1), (35844287898210348371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP8275997
  · exact FacP12.primeP2016976459
  · exact FacP22.primeP35844287898210348371

private theorem hprime_3377 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (29851, 1), (15247537, 1), (143219692543, 1), (221756439187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP2.primeP29851
  · exact FacP8.primeP15247537
  · exact FacP14.primeP143219692543
  · exact FacP14.primeP221756439187

private theorem hprime_3378 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (67, 1), (290383, 1), (8766884829640481687501409497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP4.primeP290383
  · exact FacP27.primeP8766884829640481687501409497

private theorem hprime_3379 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (241, 1), (131741569674118186816726801325101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP241
  · exact FacP29.primeP131741569674118186816726801325101

private theorem hprime_3380 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (89, 1), (161267, 1), (19135865018654004162708842101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP89
  · exact FacP3.primeP161267
  · exact FacP27.primeP19135865018654004162708842101

private theorem hprime_3381 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (29, 1), (78839, 1), (441895940102031412274638057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP3.primeP78839
  · exact FacP27.primeP441895940102031412274638057

private theorem hprime_3382 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (10358367463, 1), (63225037375969148596441901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP13.primeP10358367463
  · exact FacP26.primeP63225037375969148596441901

private theorem hprime_3383 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (101, 1), (1749686506994922020608615726463483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP30.primeP1749686506994922020608615726463483

private theorem hprime_3384 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (3332279, 1), (4827439424789939108417318137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP7.primeP3332279
  · exact FacP27.primeP4827439424789939108417318137

private theorem hprime_3385 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (47, 1), (11447, 1), (82100621, 1), (588925574997029906837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP1.primeP11447
  · exact FacP9.primeP82100621
  · exact FacP23.primeP588925574997029906837

private theorem hprime_3386 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (617, 1), (29861034609067, 1), (9254647911226720451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP617
  · exact FacP17.primeP29861034609067
  · exact FacP22.primeP9254647911226720451

private theorem hprime_3387 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (1667, 1), (106911647, 1), (774786575611, 1), (5471533179389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1667
  · exact FacP9.primeP106911647
  · exact FacP15.primeP774786575611
  · exact FacP16.primeP5471533179389

private theorem hprime_3388 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (82102583, 1), (154969374321784366182837463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP9.primeP82102583
  · exact FacP26.primeP154969374321784366182837463

private theorem hprime_3389 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1847, 1), (4099, 1), (5133613, 1), (219023734858519657325953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1847
  · exact FacP0.primeP4099
  · exact FacP7.primeP5133613
  · exact FacP25.primeP219023734858519657325953

private theorem hprime_3390 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (178559, 1), (5009689685717290170716824491889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP178559
  · exact FacP29.primeP5009689685717290170716824491889

private theorem hprime_3391 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (691, 1), (1031, 1), (228889267, 1), (60790477549, 1), (85979510053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP691
  · exact FacP0.primeP1031
  · exact FacP10.primeP228889267
  · exact FacP14.primeP60790477549
  · exact FacP14.primeP85979510053

private theorem hprime_3392 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (32475939059, 1), (26239782890684461930707251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP32475939059
  · exact FacP26.primeP26239782890684461930707251

private theorem hprime_3393 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1156709, 1), (401134760858213, 1), (18341589227239591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1156709
  · exact FacP18.primeP401134760858213
  · exact FacP20.primeP18341589227239591

private theorem hprime_3394 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (40739, 1), (294585126095464854121142108563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP2.primeP40739
  · exact FacP28.primeP294585126095464854121142108563

private theorem hprime_3395 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (227, 1), (50707, 1), (2299598980999, 1), (6437558863726303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP2.primeP50707
  · exact FacP16.primeP2299598980999
  · exact FacP19.primeP6437558863726303

private theorem hprime_3396 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (740220379, 1), (2464858189, 1), (1686260707462543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP11.primeP740220379
  · exact FacP12.primeP2464858189
  · exact FacP19.primeP1686260707462543

private theorem hprime_3397 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (359, 1), (30037168033638393507148788203029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP359
  · exact FacP29.primeP30037168033638393507148788203029

private theorem hprime_3398 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1493, 1), (31079, 1), (85091, 1), (217773019, 1), (9895793557977997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1493
  · exact FacP2.primeP31079
  · exact FacP3.primeP85091
  · exact FacP10.primeP217773019
  · exact FacP19.primeP9895793557977997

private theorem hprime_3399 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (193, 1), (293, 1), (886247, 1), (5386039, 1), (1399535908077887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP193
  · exact FacP0.primeP293
  · exact FacP5.primeP886247
  · exact FacP7.primeP5386039
  · exact FacP19.primeP1399535908077887

private theorem hprime_3400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (43, 1), (2035581047, 1), (99012513237843081640811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP12.primeP2035581047
  · exact FacP24.primeP99012513237843081640811

private theorem hprime_3401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (61, 1), (557, 1), (38377, 1), (734411, 1), (1007231, 1), (464241706712573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP61
  · exact FacP0.primeP557
  · exact FacP2.primeP38377
  · exact FacP5.primeP734411
  · exact FacP5.primeP1007231
  · exact FacP18.primeP464241706712573

private theorem hprime_3402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (349342035031477, 1), (6151523898225515957393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP349342035031477
  · exact FacP24.primeP6151523898225515957393

private theorem hprime_3403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1222271, 1), (3949819, 1), (4220947719616340376493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1222271
  · exact FacP7.primeP3949819
  · exact FacP24.primeP4220947719616340376493

private theorem hprime_3404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (47, 1), (155696807308359978311691503020651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP29.primeP155696807308359978311691503020651

private theorem hprime_3405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (443, 1), (709, 1), (2731, 1), (80111, 1), (793328108655936541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP443
  · exact FacP0.primeP709
  · exact FacP0.primeP2731
  · exact FacP3.primeP80111
  · exact FacP21.primeP793328108655936541

private theorem hprime_3406 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (23, 1), (73, 1), (359, 1), (397, 1), (124230947, 1), (263358569, 1), (4997904931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP73
  · exact FacP0.primeP359
  · exact FacP0.primeP397
  · exact FacP10.primeP124230947
  · exact FacP10.primeP263358569
  · exact FacP12.primeP4997904931

private theorem hprime_3407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (64890281, 1), (62752212079, 1), (209102699433913741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP64890281
  · exact FacP14.primeP62752212079
  · exact FacP20.primeP209102699433913741

private theorem hprime_3408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (24971, 1), (2130410888805392671533329033407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP24971
  · exact FacP28.primeP2130410888805392671533329033407

private theorem hprime_3409 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (91193957, 1), (64379764047349304728216171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP9.primeP91193957
  · exact FacP26.primeP64379764047349304728216171

private theorem hprime_3410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (30677, 1), (70038016615753197680921130660893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP30677
  · exact FacP29.primeP70038016615753197680921130660893

private theorem hprime_3411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (229, 1), (17539, 1), (939914776085652636700912414207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP229
  · exact FacP1.primeP17539
  · exact FacP28.primeP939914776085652636700912414207

private theorem hprime_3412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (77308669, 1), (137879867, 1), (3333288619, 1), (23953460939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP77308669
  · exact FacP10.primeP137879867
  · exact FacP12.primeP3333288619
  · exact FacP13.primeP23953460939

private theorem hprime_3413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (4597, 1), (21572119, 1), (128077111306081444016327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP4597
  · exact FacP8.primeP21572119
  · exact FacP25.primeP128077111306081444016327

private theorem hprime_3414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (21370225188670496060316226745511499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP30.primeP21370225188670496060316226745511499

private theorem hprime_3415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (15263, 1), (214657441, 1), (259691074570539535865399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP15263
  · exact FacP10.primeP214657441
  · exact FacP25.primeP259691074570539535865399

private theorem hprime_3416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (857, 1), (3386366443, 1), (907635399989514243011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP857
  · exact FacP12.primeP3386366443
  · exact FacP23.primeP907635399989514243011

private theorem hprime_3417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (13280149, 1), (129712097, 1), (1267221960183557723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP8.primeP13280149
  · exact FacP10.primeP129712097
  · exact FacP21.primeP1267221960183557723

private theorem hprime_3418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (274230304809293043087452427257605229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP30.primeP274230304809293043087452427257605229

private theorem hprime_3419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (224717, 1), (2293627111887956439706785488939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP4.primeP224717
  · exact FacP28.primeP2293627111887956439706785488939

private theorem hprime_3420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (31247, 1), (8742497, 1), (10126861, 1), (31357003, 1), (338081813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP2.primeP31247
  · exact FacP8.primeP8742497
  · exact FacP8.primeP10126861
  · exact FacP9.primeP31357003
  · exact FacP10.primeP338081813

private theorem hprime_3421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (131, 1), (5717, 1), (623311553, 1), (1179539467142880101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP131
  · exact FacP0.primeP5717
  · exact FacP11.primeP623311553
  · exact FacP21.primeP1179539467142880101

private theorem hprime_3422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (43, 1), (71, 1), (241, 1), (6263987352837676062128063611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP71
  · exact FacP0.primeP241
  · exact FacP27.primeP6263987352837676062128063611

private theorem hprime_3423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (673, 1), (335467811030141, 1), (37644662186203723253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP673
  · exact FacP18.primeP335467811030141
  · exact FacP22.primeP37644662186203723253

private theorem hprime_3424 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (21839, 1), (1169733689641768193345373034433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP21839
  · exact FacP28.primeP1169733689641768193345373034433

private theorem hprime_3425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3559469, 1), (347300929523799336241050620419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3559469
  · exact FacP28.primeP347300929523799336241050620419

private theorem hprime_3426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1170033539, 1), (3934717327, 1), (184685909373583391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP1170033539
  · exact FacP12.primeP3934717327
  · exact FacP20.primeP184685909373583391

private theorem hprime_3427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10887132967, 1), (166162143967, 1), (16523917110733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP10887132967
  · exact FacP14.primeP166162143967
  · exact FacP17.primeP16523917110733

private theorem hprime_3428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (863, 1), (26624193304363205967737573057857, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP863
  · exact FacP29.primeP26624193304363205967737573057857

private theorem hprime_3429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (167, 1), (11243, 1), (45777758519, 1), (16719356191126769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP167
  · exact FacP1.primeP11243
  · exact FacP14.primeP45777758519
  · exact FacP20.primeP16719356191126769

private theorem hprime_3430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (109, 1), (13974651385195731068200655613017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP109
  · exact FacP29.primeP13974651385195731068200655613017

private theorem hprime_3431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5477, 1), (1550996823950677858524871239407257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5477
  · exact FacP30.primeP1550996823950677858524871239407257

private theorem hprime_3432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (24181, 1), (552001, 1), (841946429, 1), (3287381848647791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP24181
  · exact FacP5.primeP552001
  · exact FacP11.primeP841946429
  · exact FacP19.primeP3287381848647791

private theorem hprime_3433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2843, 1), (4937, 1), (277169, 1), (218384149473929667912353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2843
  · exact FacP0.primeP4937
  · exact FacP4.primeP277169
  · exact FacP25.primeP218384149473929667912353

private theorem hprime_3434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (23582393, 1), (36024977596042402675254349261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP23582393
  · exact FacP28.primeP36024977596042402675254349261

private theorem hprime_3435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (281, 1), (1373, 1), (227758182752803, 1), (237388497872039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP281
  · exact FacP0.primeP1373
  · exact FacP18.primeP227758182752803
  · exact FacP18.primeP237388497872039

private theorem hprime_3436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (367, 1), (2562463, 1), (9030714756297669841146368539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP367
  · exact FacP6.primeP2562463
  · exact FacP27.primeP9030714756297669841146368539

private theorem hprime_3437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (227, 1), (307, 1), (66571, 1), (1963127, 1), (379616770373678543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP0.primeP227
  · exact FacP0.primeP307
  · exact FacP3.primeP66571
  · exact FacP6.primeP1963127
  · exact FacP21.primeP379616770373678543

private theorem hprime_3438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (937, 1), (3967, 1), (8803, 1), (5677007356110911077083403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP937
  · exact FacP0.primeP3967
  · exact FacP0.primeP8803
  · exact FacP26.primeP5677007356110911077083403

private theorem hprime_3439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (30197, 1), (36104138919293625987123611687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP30197
  · exact FacP28.primeP36104138919293625987123611687

private theorem hprime_3440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (79, 2), (101, 1), (23142640521670518287961051653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP79
  · exact FacP0.primeP101
  · exact FacP27.primeP23142640521670518287961051653

private theorem hprime_3441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (849001139088801105327302668764252493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP849001139088801105327302668764252493

private theorem hprime_3442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (37, 1), (59, 1), (42179, 1), (219433, 1), (41128051, 1), (35351418303059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP37
  · exact FacP0.primeP59
  · exact FacP2.primeP42179
  · exact FacP4.primeP219433
  · exact FacP9.primeP41128051
  · exact FacP17.primeP35351418303059

private theorem hprime_3443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (6180988873802663, 1), (547220578950867323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP19.primeP6180988873802663
  · exact FacP21.primeP547220578950867323

private theorem hprime_3444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1376447, 1), (47250338328976886873972963653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP6.primeP1376447
  · exact FacP28.primeP47250338328976886873972963653

private theorem hprime_3445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (461, 1), (265079, 1), (5715903650131, 1), (1215240153031561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP461
  · exact FacP4.primeP265079
  · exact FacP16.primeP5715903650131
  · exact FacP19.primeP1215240153031561

private theorem hprime_3446 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 2), (22679, 1), (196755605308789370570582901011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP22679
  · exact FacP28.primeP196755605308789370570582901011

private theorem hprime_3447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (21706744858103976236463017658520033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP21706744858103976236463017658520033

private theorem hprime_3448 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (131, 1), (35393, 1), (125933822491, 1), (290742170012287087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP2.primeP35393
  · exact FacP14.primeP125933822491
  · exact FacP21.primeP290742170012287087

private theorem hprime_3449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (165108359451342423566660811104891297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP165108359451342423566660811104891297

private theorem hprime_3450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (154877, 1), (258836293, 1), (63575310803, 1), (332951487983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP154877
  · exact FacP10.primeP258836293
  · exact FacP14.primeP63575310803
  · exact FacP15.primeP332951487983

private theorem hprime_3451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1142783, 1), (1336529, 1), (125965951, 1), (101345788827823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1142783
  · exact FacP6.primeP1336529
  · exact FacP10.primeP125965951
  · exact FacP17.primeP101345788827823

private theorem hprime_3452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (394259, 1), (9562268907804049254209240047319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP394259
  · exact FacP29.primeP9562268907804049254209240047319

private theorem hprime_3453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (307, 1), (12941, 1), (213524533350128305149251321689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP307
  · exact FacP1.primeP12941
  · exact FacP28.primeP213524533350128305149251321689

private theorem hprime_3454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (59, 1), (277, 1), (11549, 1), (4428030968269, 1), (17857223483633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP277
  · exact FacP1.primeP11549
  · exact FacP16.primeP4428030968269
  · exact FacP17.primeP17857223483633

private theorem hprime_3455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2089, 1), (2821537, 1), (23354504632793, 1), (61639988123543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2089
  · exact FacP6.primeP2821537
  · exact FacP17.primeP23354504632793
  · exact FacP17.primeP61639988123543

private theorem hprime_3456 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (683, 1), (1657, 1), (38593, 1), (776844124343663344045817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP683
  · exact FacP0.primeP1657
  · exact FacP2.primeP38593
  · exact FacP25.primeP776844124343663344045817

private theorem hprime_3457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (1181, 1), (1723, 1), (6294026759, 1), (5862645171219894613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP1181
  · exact FacP0.primeP1723
  · exact FacP12.primeP6294026759
  · exact FacP22.primeP5862645171219894613

private theorem hprime_3458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4643, 1), (40353090727, 1), (1253950525488644114737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4643
  · exact FacP13.primeP40353090727
  · exact FacP23.primeP1253950525488644114737

private theorem hprime_3459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (103, 1), (20770585535929, 1), (500988374783705519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP103
  · exact FacP17.primeP20770585535929
  · exact FacP21.primeP500988374783705519

private theorem hprime_3460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41199937, 1), (20580645065211877638976016731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP41199937
  · exact FacP27.primeP20580645065211877638976016731

private theorem hprime_3461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101171393, 1), (7588149307313, 1), (2795042922278279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP101171393
  · exact FacP16.primeP7588149307313
  · exact FacP19.primeP2795042922278279

private theorem hprime_3462 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (97, 1), (36389, 1), (1300573, 1), (696932213617851090569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP97
  · exact FacP2.primeP36389
  · exact FacP6.primeP1300573
  · exact FacP23.primeP696932213617851090569

private theorem hprime_3463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (881, 1), (49331, 1), (6228667, 1), (7006561, 1), (20482878670307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP881
  · exact FacP2.primeP49331
  · exact FacP7.primeP6228667
  · exact FacP7.primeP7006561
  · exact FacP17.primeP20482878670307

private theorem hprime_3464 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (17, 1), (23, 1), (29, 1), (20149, 1), (132829977765584722326168797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP1.primeP20149
  · exact FacP26.primeP132829977765584722326168797

private theorem hprime_3465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (1987, 1), (147186259236840488349590826660587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP1987
  · exact FacP29.primeP147186259236840488349590826660587

private theorem hprime_3466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (10903, 1), (59834570904861929238314151394553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP10903
  · exact FacP29.primeP59834570904861929238314151394553

private theorem hprime_3467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (2729, 1), (16985251, 1), (445990932701768247563041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP2729
  · exact FacP8.primeP16985251
  · exact FacP25.primeP445990932701768247563041

private theorem hprime_3468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (439, 1), (7753, 1), (136217, 1), (2251891, 1), (4093869697935727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP439
  · exact FacP0.primeP7753
  · exact FacP3.primeP136217
  · exact FacP6.primeP2251891
  · exact FacP19.primeP4093869697935727

private theorem hprime_3469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (174773, 1), (1685777, 1), (919591609, 1), (15081926694409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP4.primeP174773
  · exact FacP6.primeP1685777
  · exact FacP11.primeP919591609
  · exact FacP17.primeP15081926694409

private theorem hprime_3470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (79, 1), (10169621189963, 1), (62052896852767437493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP16.primeP10169621189963
  · exact FacP22.primeP62052896852767437493

private theorem hprime_3471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1115541348473, 1), (3377760210046343908649179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP1115541348473
  · exact FacP25.primeP3377760210046343908649179

private theorem hprime_3472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (571, 1), (203657, 1), (130262581, 1), (55946579489785151989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP571
  · exact FacP4.primeP203657
  · exact FacP10.primeP130262581
  · exact FacP22.primeP55946579489785151989

private theorem hprime_3473 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (169484623084834736696095696494317171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP169484623084834736696095696494317171

private theorem hprime_3474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (599, 1), (17895653, 1), (1316213299956428995483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP599
  · exact FacP8.primeP17895653
  · exact FacP23.primeP1316213299956428995483

private theorem hprime_3475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (5322059, 1), (7263391, 1), (79185517, 1), (100122635455301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP5322059
  · exact FacP7.primeP7263391
  · exact FacP9.primeP79185517
  · exact FacP17.primeP100122635455301

private theorem hprime_3476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (219361, 1), (3862639357226557130416024340519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP219361
  · exact FacP29.primeP3862639357226557130416024340519

private theorem hprime_3477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (359, 1), (29399, 1), (1763137, 1), (8514697, 1), (17643664230497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP359
  · exact FacP2.primeP29399
  · exact FacP6.primeP1763137
  · exact FacP7.primeP8514697
  · exact FacP17.primeP17643664230497

private theorem hprime_3478 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (59, 1), (5443, 1), (152197, 1), (3466506651308638069441787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP5443
  · exact FacP3.primeP152197
  · exact FacP25.primeP3466506651308638069441787

private theorem hprime_3479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (22817, 1), (26638339545451, 1), (37665914044090447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP1.primeP22817
  · exact FacP17.primeP26638339545451
  · exact FacP20.primeP37665914044090447

private theorem hprime_3480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (9724860592935517860945593683960039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP30.primeP9724860592935517860945593683960039

private theorem hprime_3481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (287977, 1), (29433793883808023928282466825309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP287977
  · exact FacP29.primeP29433793883808023928282466825309

private theorem hprime_3482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (61, 1), (12941, 1), (8360378826077, 1), (67593544953579893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP61
  · exact FacP1.primeP12941
  · exact FacP16.primeP8360378826077
  · exact FacP20.primeP67593544953579893

private theorem hprime_3483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (313, 1), (2705477464121729720206488698780099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP313
  · exact FacP30.primeP2705477464121729720206488698780099

private theorem hprime_3484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (395657, 1), (9519906490203194740127193504101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP395657
  · exact FacP29.primeP9519906490203194740127193504101

private theorem hprime_3485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (709, 1), (2843448931, 1), (420018303960174628286401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP709
  · exact FacP12.primeP2843448931
  · exact FacP25.primeP420018303960174628286401

private theorem hprime_3486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (846676142867717333543157139827760117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP846676142867717333543157139827760117

private theorem hprime_3487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (7585629287919330060261621037450127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP7585629287919330060261621037450127

private theorem hprime_3488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (6961, 1), (93164569, 1), (3442381136111695030441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP6961
  · exact FacP9.primeP93164569
  · exact FacP24.primeP3442381136111695030441

private theorem hprime_3489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6579623, 1), (9684019, 1), (132963194606567140155469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP6579623
  · exact FacP8.primeP9684019
  · exact FacP25.primeP132963194606567140155469

private theorem hprime_3490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (137, 1), (457, 1), (2141, 1), (2939, 1), (68903492765257182874939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP137
  · exact FacP0.primeP457
  · exact FacP0.primeP2141
  · exact FacP0.primeP2939
  · exact FacP24.primeP68903492765257182874939

private theorem hprime_3491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (23, 1), (52462147, 1), (149201841629, 1), (374025526752089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP9.primeP52462147
  · exact FacP14.primeP149201841629
  · exact FacP18.primeP374025526752089

private theorem hprime_3492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (2555785403, 1), (65321312471, 1), (266730235549607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP12.primeP2555785403
  · exact FacP14.primeP65321312471
  · exact FacP18.primeP266730235549607

private theorem hprime_3493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (845984795279512112844579312036825767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP845984795279512112844579312036825767

private theorem hprime_3494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (290850611, 1), (2908467328854822945844614569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP290850611
  · exact FacP27.primeP2908467328854822945844614569

private theorem hprime_3495 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (47, 1), (397, 1), (388891117163, 1), (1013691366516247487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP397
  · exact FacP15.primeP388891117163
  · exact FacP21.primeP1013691366516247487

private theorem hprime_3496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (6217, 1), (12823, 1), (2984592278969328569531863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP6217
  · exact FacP1.primeP12823
  · exact FacP25.primeP2984592278969328569531863

private theorem hprime_3497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (281, 1), (15882261334285475165653627141513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP281
  · exact FacP29.primeP15882261334285475165653627141513

private theorem hprime_3498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (180157606828991956602162644009656157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP30.primeP180157606828991956602162644009656157

private theorem hprime_3499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (168074429, 1), (248747711, 1), (20225016822143642903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP168074429
  · exact FacP10.primeP248747711
  · exact FacP22.primeP20225016822143642903

private theorem hprime_3500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (1699, 1), (59877415065363435344395215682033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP1699
  · exact FacP29.primeP59877415065363435344395215682033

private theorem hprime_3501 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (677, 1), (244339, 1), (165518299, 1), (6175022808876176413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP677
  · exact FacP4.primeP244339
  · exact FacP10.primeP165518299
  · exact FacP22.primeP6175022808876176413

private theorem hprime_3502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (83, 1), (265283624189, 1), (10055139161098872043303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP83
  · exact FacP15.primeP265283624189
  · exact FacP24.primeP10055139161098872043303

private theorem hprime_3503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6217, 1), (262693, 1), (33770897177, 1), (83600622194413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6217
  · exact FacP4.primeP262693
  · exact FacP13.primeP33770897177
  · exact FacP17.primeP83600622194413

private theorem hprime_3504 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (857, 1), (2696521, 1), (73137382381028405194100789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP857
  · exact FacP6.primeP2696521
  · exact FacP26.primeP73137382381028405194100789

private theorem hprime_3505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (37, 1), (1129, 1), (246436373, 1), (64124566657, 1), (67373192111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP1129
  · exact FacP10.primeP246436373
  · exact FacP14.primeP64124566657
  · exact FacP14.primeP67373192111

private theorem hprime_3506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (181, 1), (1889, 1), (172987, 1), (897306094153921969244573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP181
  · exact FacP0.primeP1889
  · exact FacP4.primeP172987
  · exact FacP25.primeP897306094153921969244573

private theorem hprime_3507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7856152851889, 1), (107557702447446395767967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP7856152851889
  · exact FacP25.primeP107557702447446395767967

private theorem hprime_3508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (6242419860208079201920857363919717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP30.primeP6242419860208079201920857363919717

private theorem hprime_3509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (2281, 1), (3037691, 1), (1159161374756663047599541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP0.primeP2281
  · exact FacP7.primeP3037691
  · exact FacP25.primeP1159161374756663047599541

private theorem hprime_3510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (193, 1), (16651, 1), (37061, 1), (71059086879532236811269193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP193
  · exact FacP1.primeP16651
  · exact FacP2.primeP37061
  · exact FacP26.primeP71059086879532236811269193

private theorem hprime_3511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (3710417899, 1), (7531727933, 1), (10188654551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP12.primeP3710417899
  · exact FacP12.primeP7531727933
  · exact FacP13.primeP10188654551

private theorem hprime_3512 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (1511, 1), (2283731, 1), (373121567719, 1), (1222851553127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP1511
  · exact FacP6.primeP2283731
  · exact FacP15.primeP373121567719
  · exact FacP15.primeP1222851553127

private theorem hprime_3513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (97, 1), (757, 1), (3299, 1), (96223, 1), (415401589, 1), (5131558800001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP757
  · exact FacP0.primeP3299
  · exact FacP3.primeP96223
  · exact FacP11.primeP415401589
  · exact FacP16.primeP5131558800001

private theorem hprime_3514 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (21894673724474975212592222155976971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP21894673724474975212592222155976971

private theorem hprime_3515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (8059, 1), (2899716008487262170696596857073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP8059
  · exact FacP29.primeP2899716008487262170696596857073

private theorem hprime_3516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (73, 1), (439, 1), (29599, 1), (19278974971, 1), (49279833317017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP73
  · exact FacP0.primeP439
  · exact FacP2.primeP29599
  · exact FacP13.primeP19278974971
  · exact FacP17.primeP49279833317017

private theorem hprime_3517 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (3389, 1), (27495757, 1), (615290171, 1), (13123287824348803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3389
  · exact FacP8.primeP27495757
  · exact FacP11.primeP615290171
  · exact FacP19.primeP13123287824348803

private theorem hprime_3518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (30347, 1), (1773181, 1), (2463815704328295309847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP2.primeP30347
  · exact FacP6.primeP1773181
  · exact FacP23.primeP2463815704328295309847

private theorem hprime_3519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (443, 1), (557, 1), (10565201, 1), (165800249, 1), (150275414718347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP443
  · exact FacP0.primeP557
  · exact FacP8.primeP10565201
  · exact FacP10.primeP165800249
  · exact FacP18.primeP150275414718347

private theorem hprime_3520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (68196221, 1), (124045085168752739957096132473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP68196221
  · exact FacP28.primeP124045085168752739957096132473

private theorem hprime_3521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (49223, 1), (451183, 1), (3727837, 1), (10198418005510209619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP49223
  · exact FacP5.primeP451183
  · exact FacP7.primeP3727837
  · exact FacP22.primeP10198418005510209619

private theorem hprime_3522 : ∀ q e, (q, e) ∈ [(5, 2), (112979, 1), (266369, 1), (84601713332119641333931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP3.primeP112979
  · exact FacP4.primeP266369
  · exact FacP24.primeP84601713332119641333931

private theorem hprime_3523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (19603, 1), (36229, 1), (98893, 1), (19582244512578541081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP1.primeP19603
  · exact FacP2.primeP36229
  · exact FacP3.primeP98893
  · exact FacP22.primeP19582244512578541081

private theorem hprime_3524 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (168848770347467430227909675400534049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP168848770347467430227909675400534049

private theorem hprime_3525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (728837, 1), (802096790300353457514912379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP5.primeP728837
  · exact FacP27.primeP802096790300353457514912379

private theorem hprime_3526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (507882384721637, 1), (40540815731110759021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP18.primeP507882384721637
  · exact FacP22.primeP40540815731110759021

private theorem hprime_3527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (367745347673724237346253347109299297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP367745347673724237346253347109299297

private theorem hprime_3528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1543, 1), (13189056569678447023491514754579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1543
  · exact FacP29.primeP13189056569678447023491514754579

private theorem hprime_3529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (577, 1), (12967, 1), (112807742979042297655749449347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP577
  · exact FacP1.primeP12967
  · exact FacP28.primeP112807742979042297655749449347

private theorem hprime_3530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4091, 1), (5851, 1), (89509788266388762570731326321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4091
  · exact FacP0.primeP5851
  · exact FacP28.primeP89509788266388762570731326321

private theorem hprime_3531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (2143, 1), (6337, 1), (3654747040166241506598188839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP2143
  · exact FacP0.primeP6337
  · exact FacP27.primeP3654747040166241506598188839

private theorem hprime_3532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (684204749, 1), (12357083677314568439081573891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP684204749
  · exact FacP27.primeP12357083677314568439081573891

private theorem hprime_3533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (35588909, 1), (346331574111355070455256821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP9.primeP35588909
  · exact FacP27.primeP346331574111355070455256821

private theorem hprime_3534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (843581106825464832038144867625645269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP843581106825464832038144867625645269

private theorem hprime_3535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (650270202763881027528226057138750189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP30.primeP650270202763881027528226057138750189

private theorem hprime_3536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (53, 1), (229, 1), (6397, 1), (30626903, 1), (53073929, 1), (351746793647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP6397
  · exact FacP9.primeP30626903
  · exact FacP9.primeP53073929
  · exact FacP15.primeP351746793647

private theorem hprime_3537 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (43, 1), (173, 1), (12743, 1), (1260029663, 1), (282445421058755263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP173
  · exact FacP1.primeP12743
  · exact FacP11.primeP1260029663
  · exact FacP21.primeP282445421058755263

private theorem hprime_3538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (4057, 1), (2797757404777, 1), (3230503603929615971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4057
  · exact FacP16.primeP2797757404777
  · exact FacP21.primeP3230503603929615971

private theorem hprime_3539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (293, 1), (9533, 1), (45427, 1), (2736378349, 1), (186839262188933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP1.primeP9533
  · exact FacP2.primeP45427
  · exact FacP12.primeP2736378349
  · exact FacP18.primeP186839262188933

private theorem hprime_3540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (47, 1), (1291460207, 1), (45006697405811145134057, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP11.primeP1291460207
  · exact FacP24.primeP45006697405811145134057

private theorem hprime_3541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (19302329, 1), (23874332504489395800718351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP8.primeP19302329
  · exact FacP26.primeP23874332504489395800718351

private theorem hprime_3542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (58229, 1), (14197341838550755802759848475083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP58229
  · exact FacP29.primeP14197341838550755802759848475083

private theorem hprime_3543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (9629, 1), (5608501967, 1), (11068557238978030471781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP9629
  · exact FacP12.primeP5608501967
  · exact FacP24.primeP11068557238978030471781

private theorem hprime_3544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (673, 1), (66258373, 1), (2317085697187, 1), (81791756005411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP673
  · exact FacP9.primeP66258373
  · exact FacP16.primeP2317085697187
  · exact FacP17.primeP81791756005411

private theorem hprime_3545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (167, 1), (27050025461, 1), (39010825458205297585723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP13.primeP27050025461
  · exact FacP24.primeP39010825458205297585723

private theorem hprime_3546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1481, 1), (5009, 1), (36543623, 1), (623394859, 1), (4987914026759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1481
  · exact FacP0.primeP5009
  · exact FacP9.primeP36543623
  · exact FacP11.primeP623394859
  · exact FacP16.primeP4987914026759

private theorem hprime_3547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (109, 1), (163, 1), (331, 1), (117203, 1), (29519089600826181238637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP109
  · exact FacP0.primeP163
  · exact FacP0.primeP331
  · exact FacP3.primeP117203
  · exact FacP24.primeP29519089600826181238637

private theorem hprime_3548 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (4219, 1), (1037831, 1), (38499141117928644869924281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4219
  · exact FacP6.primeP1037831
  · exact FacP26.primeP38499141117928644869924281

private theorem hprime_3549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79427, 1), (12946160111, 1), (357224079583685414579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP79427
  · exact FacP13.primeP12946160111
  · exact FacP23.primeP357224079583685414579

private theorem hprime_3550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1451, 1), (76832491, 1), (5254602721, 1), (80179321457119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP1451
  · exact FacP9.primeP76832491
  · exact FacP12.primeP5254602721
  · exact FacP17.primeP80179321457119

private theorem hprime_3551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (47, 1), (308815795723, 1), (4465689322202397012443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP15.primeP308815795723
  · exact FacP24.primeP4465689322202397012443

private theorem hprime_3552 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (6997, 1), (24084249746976015711515178194773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP6997
  · exact FacP29.primeP24084249746976015711515178194773

private theorem hprime_3553 : ∀ q e, (q, e) ∈ [(7, 1), (23, 1), (72883675909927, 1), (2138571438875781061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP72883675909927
  · exact FacP21.primeP2138571438875781061

private theorem hprime_3554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (29, 1), (167, 1), (13537496242279359985053200763803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP167
  · exact FacP29.primeP13537496242279359985053200763803

private theorem hprime_3555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (2116579, 1), (234751172394361313744359644691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP6.primeP2116579
  · exact FacP28.primeP234751172394361313744359644691

private theorem hprime_3556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (1907, 1), (121661, 1), (289573, 1), (2944146678444068090353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP1907
  · exact FacP3.primeP121661
  · exact FacP4.primeP289573
  · exact FacP24.primeP2944146678444068090353

private theorem hprime_3557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2347711, 1), (25616879929, 1), (14006523320927912107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2347711
  · exact FacP13.primeP25616879929
  · exact FacP22.primeP14006523320927912107

private theorem hprime_3558 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (211199, 1), (2283408846679, 1), (247879017366677743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP211199
  · exact FacP16.primeP2283408846679
  · exact FacP21.primeP247879017366677743

private theorem hprime_3559 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (41984561, 1), (4011825384806016120366236399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP41984561
  · exact FacP27.primeP4011825384806016120366236399

private theorem hprime_3560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (37389145856355077, 1), (575141129841136247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP20.primeP37389145856355077
  · exact FacP21.primeP575141129841136247

private theorem hprime_3561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (181, 1), (1009, 1), (89371, 1), (230201913815581937414822809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP181
  · exact FacP0.primeP1009
  · exact FacP3.primeP89371
  · exact FacP26.primeP230201913815581937414822809

private theorem hprime_3562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (70620617, 1), (290775786351576741809780957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP9.primeP70620617
  · exact FacP27.primeP290775786351576741809780957

private theorem hprime_3563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (160483, 1), (2999597, 1), (117697331, 1), (4562898887821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP3.primeP160483
  · exact FacP7.primeP2999597
  · exact FacP10.primeP117697331
  · exact FacP16.primeP4562898887821

private theorem hprime_3564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (167, 1), (11313206415353, 1), (1988568115628069762879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP167
  · exact FacP16.primeP11313206415353
  · exact FacP23.primeP1988568115628069762879

private theorem hprime_3565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (178223, 1), (1690325347, 1), (28023291440453849130119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP178223
  · exact FacP11.primeP1690325347
  · exact FacP24.primeP28023291440453849130119

private theorem hprime_3566 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (631, 1), (3178061, 1), (703624937, 1), (713942444266361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP631
  · exact FacP7.primeP3178061
  · exact FacP11.primeP703624937
  · exact FacP18.primeP713942444266361

private theorem hprime_3567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (317, 1), (488021, 1), (267410987949515379740000063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP317
  · exact FacP5.primeP488021
  · exact FacP27.primeP267410987949515379740000063

private theorem hprime_3568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29130853, 1), (1819579717510339235603272279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP29130853
  · exact FacP27.primeP1819579717510339235603272279

private theorem hprime_3569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (3877, 1), (47491, 1), (157630564671008729464489861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP3877
  · exact FacP2.primeP47491
  · exact FacP26.primeP157630564671008729464489861

private theorem hprime_3570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (8731, 1), (1357493706689686836387249962119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP8731
  · exact FacP28.primeP1357493706689686836387249962119

private theorem hprime_3571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (109639, 1), (1036667096747, 1), (1811250035367326951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP3.primeP109639
  · exact FacP15.primeP1036667096747
  · exact FacP21.primeP1811250035367326951

private theorem hprime_3572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1318095083, 1), (40209854943073968586371607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP1318095083
  · exact FacP26.primeP40209854943073968586371607

private theorem hprime_3573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (103368284253211, 1), (917327491069212688519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP17.primeP103368284253211
  · exact FacP23.primeP917327491069212688519

private theorem hprime_3574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12539, 1), (2182639, 1), (30739832135520346526258447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12539
  · exact FacP6.primeP2182639
  · exact FacP26.primeP30739832135520346526258447

private theorem hprime_3575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (18061638155963, 1), (46577366998431923084071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP18061638155963
  · exact FacP24.primeP46577366998431923084071

private theorem hprime_3576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2371147, 1), (252043886852336866494213338779, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2371147
  · exact FacP28.primeP252043886852336866494213338779

private theorem hprime_3577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (841125699636342314222858813620356103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP841125699636342314222858813620356103

private theorem hprime_3578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31337, 1), (3967507, 1), (6765058379593358035222651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP31337
  · exact FacP7.primeP3967507
  · exact FacP26.primeP6765058379593358035222651

private theorem hprime_3579 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (547, 1), (8264542799, 1), (410054486728485701813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP547
  · exact FacP13.primeP8264542799
  · exact FacP23.primeP410054486728485701813

private theorem hprime_3580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (841015428291218610287350255669202447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP841015428291218610287350255669202447

private theorem hprime_3581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (113, 1), (161141, 1), (2306257717, 1), (15454601977594475767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP113
  · exact FacP3.primeP161141
  · exact FacP12.primeP2306257717
  · exact FacP22.primeP15454601977594475767

private theorem hprime_3582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (10645067029486534180999197940255741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP30.primeP10645067029486534180999197940255741

private theorem hprime_3583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (620992681, 1), (6162942926513, 1), (102916983876211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP11.primeP620992681
  · exact FacP16.primeP6162942926513
  · exact FacP17.primeP102916983876211

private theorem hprime_3584 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (37, 1), (733, 1), (364784714048909291388945398609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP733
  · exact FacP28.primeP364784714048909291388945398609

private theorem hprime_3585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1747, 1), (20680411, 1), (2575302628046499300170071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1747
  · exact FacP8.primeP20680411
  · exact FacP25.primeP2575302628046499300170071

private theorem hprime_3586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (199, 1), (3795643, 1), (472849547, 1), (44420277279764849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP199
  · exact FacP7.primeP3795643
  · exact FacP11.primeP472849547
  · exact FacP20.primeP44420277279764849

private theorem hprime_3587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1138367, 1), (28684574433326522743111907833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1138367
  · exact FacP28.primeP28684574433326522743111907833

private theorem hprime_3588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (89, 1), (347, 1), (6079, 1), (17597, 1), (5414511032269113161011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP89
  · exact FacP0.primeP347
  · exact FacP0.primeP6079
  · exact FacP1.primeP17597
  · exact FacP24.primeP5414511032269113161011

private theorem hprime_3589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (9839, 1), (6701207281, 1), (9153192847, 1), (13976132676599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP9839
  · exact FacP12.primeP6701207281
  · exact FacP13.primeP9153192847
  · exact FacP17.primeP13976132676599

private theorem hprime_3590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (12342389, 1), (613263100813670176865187481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP12342389
  · exact FacP27.primeP613263100813670176865187481

private theorem hprime_3591 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (157109179, 1), (20188323502857304089195233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP10.primeP157109179
  · exact FacP26.primeP20188323502857304089195233

private theorem hprime_3592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (17, 1), (4436184776831, 1), (7607843465581499311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP16.primeP4436184776831
  · exact FacP22.primeP7607843465581499311

private theorem hprime_3593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (3803005339351935609879791354645027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP3803005339351935609879791354645027

private theorem hprime_3594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (196094445709950129778100093848884961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP30.primeP196094445709950129778100093848884961

private theorem hprime_3595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (661, 1), (366343, 1), (678796903, 1), (394673374500245413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP661
  · exact FacP4.primeP366343
  · exact FacP11.primeP678796903
  · exact FacP21.primeP394673374500245413

private theorem hprime_3596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173191, 1), (1783069, 1), (14913663542583886795933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP173191
  · exact FacP6.primeP1783069
  · exact FacP24.primeP14913663542583886795933

private theorem hprime_3597 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (572311, 1), (47512693, 1), (126993599, 1), (3742804480229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP5.primeP572311
  · exact FacP9.primeP47512693
  · exact FacP10.primeP126993599
  · exact FacP16.primeP3742804480229

private theorem hprime_3598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (1307, 1), (3664947423780935107109596125181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1307
  · exact FacP29.primeP3664947423780935107109596125181

private theorem hprime_3599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (31, 1), (71, 1), (383, 1), (692651, 1), (1342077131, 1), (256995563431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP71
  · exact FacP0.primeP383
  · exact FacP5.primeP692651
  · exact FacP11.primeP1342077131
  · exact FacP15.primeP256995563431

def facTablePart_08 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 10934097341, Q := 10408473600, lo := 554785, hi := 1109567, k := 2464919210285, N0 := 1870051697422487363298567717671253715, pe := [(5, 1), (7, 1), (19, 1), (1741, 1), (1109161, 1), (12344291, 1), (117970237730911381, 1)], hprime := hprime_3200, heq := rfl },
  { C := 125067215, D := 65691648, P := 210778953977, Q := 200646391680, lo := 554807, hi := 1109611, k := 47514908813225, N0 := 694931872625742768493475087012752857175, pe := [(5, 2), (7, 1), (23, 1), (22880591409859, 1), (7545866201837133100613, 1)], hprime := hprime_3201, heq := rfl },
  { C := 125067215, D := 65691648, P := 138581254969, Q := 131919379200, lo := 554884, hi := 1109765, k := 31235392101865, N0 := 300397781266936349938546903530716570135, pe := [(5, 1), (7, 1), (8582793750483895712529911529449044861, 1)], hprime := hprime_3202, heq := rfl },
  { C := 125067215, D := 65691648, P := 210768725051, Q := 200636654400, lo := 554928, hi := 1109853, k := 47502255599435, N0 := 694864425066777102989746010100800016565, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (71, 1), (877, 1), (59809, 1), (106121, 1), (3625487, 1), (46341349411961, 1)], hprime := hprime_3203, heq := rfl },
  { C := 125067215, D := 65691648, P := 889520167, Q := 846759168, lo := 555038, hi := 1110072, k := 200437032823, N0 := 12376542517615964729469183394683017, pe := [(19, 1), (23, 1), (2677, 1), (10579606870302034475790622033, 1)], hprime := hprime_3204, heq := rfl },
  { C := 125067215, D := 65691648, P := 69492729871, Q := 66152076480, lo := 555089, hi := 1110174, k := 15657473198815, N0 := 75538174498779385173733740175367812385, pe := [(5, 1), (7, 1), (41, 1), (20809, 1), (644411, 1), (647119117, 1), (6066192656342437, 1)], hprime := hprime_3205, heq := rfl },
  { C := 125067215, D := 65691648, P := 29493091249, Q := 28075299840, lo := 555106, hi := 1110208, k := 6644914171105, N0 := 13605933046101535544958217706868331295, pe := [(5, 1), (7, 1), (19, 1), (1993, 1), (116593, 1), (203117, 1), (8492591, 1), (51043497645541, 1)], hprime := hprime_3206, heq := rfl },
  { C := 125067215, D := 65691648, P := 210748267199, Q := 200617179840, lo := 555170, hi := 1110337, k := 47476949171855, N0 := 694729539768644300552449399251772850545, pe := [(5, 1), (7, 1), (23, 1), (11033993231, 1), (1709306037799, 1), (45758032784501, 1)], hprime := hprime_3207, heq := rfl },
  { C := 125067215, D := 65691648, P := 210717580421, Q := 200587968000, lo := 555533, hi := 1111063, k := 47438989530485, N0 := 694527236370941418321908340415428389515, pe := [(5, 1), (7, 1), (23, 1), (6257, 1), (634230437607617, 1), (217410325190151967, 1)], hprime := hprime_3208, heq := rfl },
  { C := 125067215, D := 65691648, P := 210703941853, Q := 200574984960, lo := 555695, hi := 1111387, k := 47422118578765, N0 := 694437333205842424101823429723232384435, pe := [(5, 1), (7, 1), (23, 1), (10337, 1), (21559, 1), (3870918712811143160290810849, 1)], hprime := hprime_3209, heq := rfl },
  { C := 125067215, D := 65691648, P := 138547017509, Q := 131886787200, lo := 555825, hi := 1111648, k := 31174779743765, N0 := 300249367975995736697110321480506528235, pe := [(5, 1), (7, 1), (3920152919, 1), (62589668527, 1), (34962976435792417, 1)], hprime := hprime_3210, heq := rfl },
  { C := 125067215, D := 65691648, P := 210686893643, Q := 200558756160, lo := 555897, hi := 1111791, k := 47401029889115, N0 := 694324962432634121801851910503719474085, pe := [(5, 1), (7, 1), (23, 2), (43, 2), (229, 1), (10195411, 1), (8686842182798439004769, 1)], hprime := hprime_3211, heq := rfl },
  { C := 125067215, D := 65691648, P := 210683484001, Q := 200555510400, lo := 555938, hi := 1111872, k := 47396812151185, N0 := 694302489369081186738542222545914504815, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (4127, 1), (5648285610473161093145104104217, 1)], hprime := hprime_3212, heq := rfl },
  { C := 125067215, D := 65691648, P := 138540170017, Q := 131880268800, lo := 556014, hi := 1112025, k := 31162657272145, N0 := 300219689718362307287502060545611271855, pe := [(5, 1), (7, 1), (66930828885241, 1), (128157764716045789185133, 1)], hprime := hprime_3213, heq := rfl },
  { C := 125067215, D := 65691648, P := 8072922211, Q := 7684840800, lo := 556073, hi := 1112143, k := 1815697864435, N0 := 1019410903907228808203193196979767565, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (37, 1), (29089531, 1), (67148720345538030076099, 1)], hprime := hprime_3214, heq := rfl },
  { C := 125067215, D := 65691648, P := 69482331697, Q := 66142177920, lo := 556241, hi := 1112479, k := 15622698010465, N0 := 75515570404442453033808385242178943135, pe := [(5, 1), (7, 1), (13, 1), (2801, 1), (59253226206058631363059806146297, 1)], hprime := hprime_3215, heq := rfl },
  { C := 125067215, D := 65691648, P := 138529898779, Q := 131870491200, lo := 556298, hi := 1112592, k := 31144473564715, N0 := 300175175082258846447264078815235107285, pe := [(5, 1), (7, 1), (127, 1), (16091, 1), (82090194569, 1), (51124454540651460547, 1)], hprime := hprime_3216, heq := rfl },
  { C := 125067215, D := 65691648, P := 92163185657, Q := 87732718080, lo := 556499, hi := 1112995, k := 20712740256425, N0 := 132862583912541588997015219229364421975, pe := [(5, 2), (7, 2), (919, 1), (108707, 1), (24788095489387, 1), (43797611119001, 1)], hprime := hprime_3217, heq := rfl },
  { C := 125067215, D := 65691648, P := 210635749013, Q := 200510069760, lo := 556505, hi := 1113007, k := 47337763820165, N0 := 693987904667445484736168147150061383035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (797214825886319, 1), (83183521506211092821, 1)], hprime := hprime_3218, heq := rfl },
  { C := 125067215, D := 65691648, P := 210632339371, Q := 200506824000, lo := 556545, hi := 1113088, k := 47333546082235, N0 := 693965437059336176656281538622744477765, pe := [(5, 1), (7, 1), (23, 1), (364534387603, 1), (2364849230221495584628091, 1)], hprime := hprime_3219, heq := rfl },
  { C := 125067215, D := 65691648, P := 138519627541, Q := 131860713600, lo := 556581, hi := 1113160, k := 31126289857285, N0 := 300130663746571405536035388691219006715, pe := [(5, 1), (7, 1), (525353, 1), (259752271875979, 1), (62839359965930627, 1)], hprime := hprime_3220, heq := rfl },
  { C := 125067215, D := 65691648, P := 210625520087, Q := 200500332480, lo := 556627, hi := 1113250, k := 47325110606375, N0 := 693920502934206285893192937454208280025, pe := [(5, 2), (7, 1), (23, 1), (811, 1), (212580282891057366763888746338531, 1)], hprime := hprime_3221, heq := rfl },
  { C := 125067215, D := 65691648, P := 32412643931, Q := 30854503680, lo := 556631, hi := 1113259, k := 7282685707115, N0 := 16432992421758987826139833243679784085, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (4733, 1), (64332703, 1), (396703257292551841187, 1)], hprime := hprime_3222, heq := rfl },
  { C := 125067215, D := 65691648, P := 28643765999, Q := 27266803200, lo := 556690, hi := 1113376, k := 6435192724415, N0 := 12833584445162944210725376664453227585, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53521214609600034242030888773081, 1)], hprime := hprime_3223, heq := rfl },
  { C := 125067215, D := 65691648, P := 10931273671, Q := 10405785600, lo := 556846, hi := 1113689, k := 2455162541335, N0 := 1869085948708237826937950487261522665, pe := [(5, 1), (7, 1), (4007, 1), (13327291159814879866932514437317, 1)], hprime := hprime_3224, heq := rfl },
  { C := 125067215, D := 65691648, P := 138509356303, Q := 131850936000, lo := 556865, hi := 1113728, k := 31108106149855, N0 := 300086155711299984553815990173562970145, pe := [(5, 1), (7, 1), (2111, 1), (1164571, 1), (55776053, 1), (62528200897346523379, 1)], hprime := hprime_3225, heq := rfl },
  { C := 125067215, D := 65691648, P := 92156295853, Q := 87726159360, lo := 556932, hi := 1113862, k := 20695087291165, N0 := 132842719766286169706337029177817720035, pe := [(5, 1), (7, 1), (37, 1), (173, 1), (701, 1), (845870480525565995928182514901, 1)], hprime := hprime_3226, heq := rfl },
  { C := 125067215, D := 65691648, P := 138505932557, Q := 131847676800, lo := 556960, hi := 1113917, k := 31102044914045, N0 := 300071320432968626432856033246868749955, pe := [(5, 1), (7, 1), (397, 1), (173582533, 1), (251449481, 1), (494776624239766873, 1)], hprime := hprime_3227, heq := rfl },
  { C := 125067215, D := 65691648, P := 210591423667, Q := 200467874880, lo := 557033, hi := 1114063, k := 47282933227075, N0 := 693695854130331340011442249333479547325, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (89, 2), (1511, 1), (139883, 1), (20170643, 1), (392582289634559, 1)], hprime := hprime_3228, heq := rfl },
  { C := 125067215, D := 65691648, P := 15433741889, Q := 14691811200, lo := 557141, hi := 1114280, k := 3464579646065, N0 := 3725891496838517441211401231840705935, pe := [(5, 1), (23, 1), (593, 1), (5563336467817, 1), (9820697706527550749, 1)], hprime := hprime_3229, heq := rfl },
  { C := 125067215, D := 65691648, P := 210574375457, Q := 200451646080, lo := 557236, hi := 1114470, k := 47261844537425, N0 := 693583543367002934529124603849335340975, pe := [(5, 2), (7, 1), (23, 1), (1451, 1), (35162737, 1), (4441494439, 1), (760420275025843, 1)], hprime := hprime_3230, heq := rfl },
  { C := 125067215, D := 65691648, P := 10930708937, Q := 10405248000, lo := 557260, hi := 1114517, k := 2453211207545, N0 := 1868892828897549270461814197909432455, pe := [(5, 1), (7, 1), (47, 1), (31693140446951, 1), (35847033368663913029, 1)], hprime := hprime_3231, heq := rfl },
  { C := 125067215, D := 65691648, P := 69471933523, Q := 66132279360, lo := 557398, hi := 1114794, k := 15587922822115, N0 := 75492969692643861146351251234774957085, pe := [(5, 1), (7, 1), (17, 1), (103, 1), (13373639, 1), (13945216379, 1), (6605070629790701, 1)], hprime := hprime_3232, heq := rfl },
  { C := 125067215, D := 65691648, P := 22946419939, Q := 21843339840, lo := 557487, hi := 1114971, k := 5147836112755, N0 := 8236024156156241685771093400790933645, pe := [(5, 1), (7, 1), (619, 1), (380153434394472267979279640008813, 1)], hprime := hprime_3233, heq := rfl },
  { C := 125067215, D := 65691648, P := 210550507963, Q := 200428925760, lo := 557522, hi := 1115040, k := 47232320371915, N0 := 693426323573585322407464522576900031285, pe := [(5, 1), (7, 1), (23, 1), (16217, 1), (1758248747, 1), (5557264841, 1), (5436163573843, 1)], hprime := hprime_3234, heq := rfl },
  { C := 125067215, D := 65691648, P := 138485390081, Q := 131828121600, lo := 557529, hi := 1115056, k := 31065677499185, N0 := 299982316463951190874784638768210244815, pe := [(5, 1), (7, 1), (10781, 1), (11764604993, 1), (67575802843874981749673, 1)], hprime := hprime_3235, heq := rfl },
  { C := 125067215, D := 65691648, P := 210543688679, Q := 200422434240, lo := 557603, hi := 1115203, k := 47223884896055, N0 := 693381406905875037991329775585925638345, pe := [(5, 1), (7, 1), (23, 1), (162409627, 1), (5303524049199336169980085327, 1)], hprime := hprime_3236, heq := rfl },
  { C := 125067215, D := 65691648, P := 835021129, Q := 794880000, lo := 557712, hi := 1115422, k := 187254294265, N0 := 10906431260141160559379870038505735, pe := [(5, 1), (23, 1), (137, 1), (389, 1), (587, 1), (3031632515473972966270579, 1)], hprime := hprime_3237, heq := rfl },
  { C := 125067215, D := 65691648, P := 210533459753, Q := 200412696960, lo := 557725, hi := 1115448, k := 47211231682265, N0 := 693314034632031424858839194814708080935, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (733, 1), (11428051, 1), (17801223469, 1), (140871862934681, 1)], hprime := hprime_3238, heq := rfl },
  { C := 125067215, D := 65691648, P := 210530050111, Q := 200409451200, lo := 557766, hi := 1115529, k := 47207013944335, N0 := 693291577934809370745798745148367303665, pe := [(5, 1), (7, 1), (23, 2), (233609863, 1), (160288008609588343808219197, 1)], hprime := hprime_3239, heq := rfl },
  { C := 125067215, D := 65691648, P := 10287476911, Q := 9792921600, lo := 5578456, hi := 11156910, k := 230642020735, N0 := 1655406983561209203723168534015643265, pe := [(5, 1), (7, 2), (23, 1), (170141, 1), (1726640333403526731678495079, 1)], hprime := hprime_3240, heq := rfl },
  { C := 125067215, D := 65691648, P := 210509592259, Q := 200389976640, lo := 558011, hi := 1116019, k := 47181707516755, N0 := 693156845389098123844348358353005929645, pe := [(5, 1), (7, 1), (23, 1), (861064404210059781173103550749075689, 1)], hprime := hprime_3241, heq := rfl },
  { C := 125067215, D := 65691648, P := 10929579469, Q := 10404172800, lo := 558090, hi := 1116178, k := 2449308539965, N0 := 1868506619208333508305528775935108035, pe := [(5, 1), (7, 1), (173, 1), (1479718937251, 1), (208545710445470588087, 1)], hprime := hprime_3242, heq := rfl },
  { C := 125067215, D := 65691648, P := 6702447079, Q := 6380236800, lo := 5581342, hi := 11162681, k := 150189077815, N0 := 702673901030387639492810757655530185, pe := [(5, 1), (7, 1), (23, 1), (137, 1), (487, 1), (751, 1), (1069, 1), (15607, 1), (395293, 1), (2641509749947, 1)], hprime := hprime_3243, heq := rfl },
  { C := 125067215, D := 65691648, P := 210472086197, Q := 200354273280, lo := 558461, hi := 1116919, k := 47135312399525, N0 := 692909869727559446055026511011552342875, pe := [(5, 3), (7, 1), (23, 1), (3701, 1), (362728067483, 1), (25647238544899685761, 1)], hprime := hprime_3244, heq := rfl },
  { C := 125067215, D := 65691648, P := 210458447629, Q := 200341290240, lo := 558625, hi := 1117246, k := 47118441447805, N0 := 692820071306978089916664725384727166595, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (169928569, 1), (1209168119569, 1), (24784763978231, 1)], hprime := hprime_3245, heq := rfl },
  { C := 125067215, D := 65691648, P := 122486225023, Q := 116597880000, lo := 5587776, hi := 11175550, k := 2741522559055, N0 := 234672141225428415424828374516871040945, pe := [(5, 1), (7, 1), (89, 1), (277, 1), (70157, 1), (387820469, 1), (1007591861, 1), (9920586043, 1)], hprime := hprime_3246, heq := rfl },
  { C := 125067215, D := 65691648, P := 210441399419, Q := 200325061440, lo := 558830, hi := 1117656, k := 47097352758155, N0 := 692707831464416835218847112496927792245, pe := [(5, 1), (7, 1), (23, 1), (571, 1), (883, 1), (1706700852525052451061786202513, 1)], hprime := hprime_3247, heq := rfl },
  { C := 125067215, D := 65691648, P := 210431170493, Q := 200315324160, lo := 558953, hi := 1117902, k := 47084699544365, N0 := 692640491923234983986895008308638618835, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (827, 1), (20128783, 1), (1396970531596728834360191, 1)], hprime := hprime_3248, heq := rfl },
  { C := 125067215, D := 65691648, P := 210420941567, Q := 200305586880, lo := 559076, hi := 1118148, k := 47072046330575, N0 := 692573155655319308944996751778642283825, pe := [(5, 2), (7, 1), (23, 1), (172067864759085542595030248889103673, 1)], hprime := hprime_3249, heq := rfl },
  { C := 125067215, D := 65691648, P := 138427186399, Q := 131772715200, lo := 559150, hi := 1118296, k := 30962636490415, N0 := 299730210244105334140395299861276981585, pe := [(5, 1), (7, 1), (47, 1), (586121, 1), (310868941290378529151384755213, 1)], hprime := hprime_3250, heq := rfl },
  { C := 125067215, D := 65691648, P := 210407302999, Q := 200292603840, lo := 559240, hi := 1118477, k := 47055175378855, N0 := 692483379056512460740327283873769363545, pe := [(5, 1), (7, 1), (23, 1), (860227800070201814584257495495365669, 1)], hprime := hprime_3251, heq := rfl },
  { C := 125067215, D := 65691648, P := 900462049, Q := 857175040, lo := 559394, hi := 1118785, k := 201322508305, N0 := 12682899816279688524025228064346095, pe := [(5, 1), (23, 1), (557, 1), (619, 1), (1977259, 1), (5279303, 1), (30643243185383, 1)], hprime := hprime_3252, heq := rfl },
  { C := 125067215, D := 65691648, P := 175540303907, Q := 167101462080, lo := 5594051, hi := 11188100, k := 3924587306675, N0 := 481992996193375602686729939357528891725, pe := [(5, 2), (7, 1), (23, 1), (863, 1), (20867447, 1), (292845863, 1), (22706784320542603, 1)], hprime := hprime_3253, heq := rfl },
  { C := 125067215, D := 65691648, P := 210386845147, Q := 200273129280, lo := 559486, hi := 1118970, k := 47029868951275, N0 := 692348725069189442400169240877436111125, pe := [(5, 3), (7, 1), (23, 1), (1101307, 1), (185228497, 1), (1702639579, 1), (99048996689, 1)], hprime := hprime_3254, heq := rfl },
  { C := 125067215, D := 65691648, P := 92114957029, Q := 87686807040, lo := 559546, hi := 1119089, k := 20589169499605, N0 := 132723566074696620539292568436906762795, pe := [(5, 1), (7, 2), (541728841121210696078745177293496991, 1)], hprime := hprime_3255, heq := rfl },
  { C := 125067215, D := 65691648, P := 210376616221, Q := 200263392000, lo := 559610, hi := 1119216, k := 47017215737485, N0 := 692281402985427197515170990866708742515, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (2099, 1), (76883, 1), (75056045033401167836188489, 1)], hprime := hprime_3256, heq := rfl },
  { C := 125067215, D := 65691648, P := 50231820883, Q := 47817000000, lo := 5596173, hi := 11192344, k := 1122616349155, N0 := 39467978107945775946065049460423650845, pe := [(5, 1), (7, 1), (23, 1), (61, 1), (338391151697089, 1), (2375199891449053901, 1)], hprime := hprime_3257, heq := rfl },
  { C := 125067215, D := 65691648, P := 210369796937, Q := 200256900480, lo := 559692, hi := 1119381, k := 47008780261625, N0 := 692236523414733576586313184003053184775, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (67, 1), (121875460339, 1), (1620146178585536037299, 1)], hprime := hprime_3258, heq := rfl },
  { C := 125067215, D := 65691648, P := 28727783527, Q := 27346737600, lo := 5597381, hi := 11194759, k := 641890362295, N0 := 12908960588868146819776320209127365705, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (1681717, 1), (35631571369, 1), (11548036072068707, 1)], hprime := hprime_3259, heq := rfl },
  { C := 125067215, D := 65691648, P := 10927320533, Q := 10402022400, lo := 559759, hi := 1119515, k := 2441503204805, N0 := 1867734319558547387176906558905883195, pe := [(5, 1), (7, 1), (8269, 1), (36713, 1), (175781913780226892011423141, 1)], hprime := hprime_3260, heq := rfl },
  { C := 125067215, D := 65691648, P := 138403220177, Q := 131749900800, lo := 559820, hi := 1119637, k := 30920207839745, N0 := 299626432604522245802870725107978784255, pe := [(5, 1), (7, 1), (8560755217272064165796306431656536693, 1)], hprime := hprime_3261, heq := rfl },
  { C := 125067215, D := 65691648, P := 65246808821, Q := 62110164480, lo := 5598390, hi := 11196777, k := 1457604622565, N0 := 66589474353889924276620189883296548635, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (3331, 1), (7057, 1), (214684871747700526370643979, 1)], hprime := hprime_3262, heq := rfl },
  { C := 125067215, D := 65691648, P := 122482801277, Q := 116594620800, lo := 5600001, hi := 11200000, k := 2735461323245, N0 := 234659022163427420388700052897410100755, pe := [(5, 1), (7, 1), (704647, 1), (4254435883141, 1), (2236431610053105659, 1)], hprime := hprime_3263, heq := rfl },
  { C := 125067215, D := 65691648, P := 210339110159, Q := 200227688640, lo := 560063, hi := 1120122, k := 46970820620255, N0 := 692034583349576251451749215237213786145, pe := [(5, 1), (7, 1), (23, 1), (163927, 1), (301079, 1), (5279341, 1), (3299295747898029713, 1)], hprime := hprime_3264, heq := rfl },
  { C := 125067215, D := 65691648, P := 210335700517, Q := 200224442880, lo := 560104, hi := 1120205, k := 46966602882325, N0 := 692012147383039979875716467406727652075, pe := [(5, 2), (7, 1), (23, 1), (233, 1), (311, 1), (3319, 1), (80923, 1), (8833896286415660301313, 1)], hprime := hprime_3265, heq := rfl },
  { C := 125067215, D := 65691648, P := 210328881233, Q := 200217951360, lo := 560186, hi := 1120369, k := 46958167406465, N0 := 691967276541056162120335587631852996735, pe := [(5, 1), (7, 1), (23, 1), (293, 1), (61519, 1), (349903, 1), (136290355026574520145527, 1)], hprime := hprime_3266, heq := rfl },
  { C := 125067215, D := 65691648, P := 13307656469, Q := 12667930800, lo := 560531, hi := 1121059, k := 2969249352965, N0 := 2770070966457177711912125276379575035, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (27529, 1), (386992062061829931815851661, 1)], hprime := hprime_3267, heq := rfl },
  { C := 125067215, D := 65691648, P := 138375830209, Q := 131723827200, lo := 560588, hi := 1121174, k := 30871717953265, N0 := 299507851590629325324809345622800318735, pe := [(5, 1), (7, 1), (99523, 1), (4133964371, 1), (20799360362715629084237, 1)], hprime := hprime_3268, heq := rfl },
  { C := 125067215, D := 65691648, P := 138372406463, Q := 131720568000, lo := 560685, hi := 1121366, k := 30865656717455, N0 := 299493030614100720229556318990333042545, pe := [(5, 1), (7, 1), (21139, 1), (21797195227, 1), (103770888383, 1), (178960872613, 1)], hprime := hprime_3269, heq := rfl },
  { C := 125067215, D := 65691648, P := 210274326961, Q := 200166019200, lo := 560847, hi := 1121691, k := 46890683599585, N0 := 691608362177444439118150111965541168415, pe := [(5, 1), (7, 1), (23, 1), (14767, 1), (68501, 1), (121691989, 1), (6979321097833455781, 1)], hprime := hprime_3270, heq := rfl },
  { C := 125067215, D := 65691648, P := 10925626331, Q := 10400409600, lo := 561017, hi := 1122032, k := 2435649203435, N0 := 1867155199583772524116394944688460565, pe := [(5, 1), (7, 1), (17, 2), (584647937749, 1), (315733096698599709419, 1)], hprime := hprime_3271, heq := rfl },
  { C := 125067215, D := 65691648, P := 210243640183, Q := 200136807360, lo := 561219, hi := 1122436, k := 46852723958215, N0 := 691406513763740047305093877631901244985, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (619, 1), (10091, 1), (39791, 1), (1583837, 1), (21602102349781139, 1)], hprime := hprime_3272, heq := rfl },
  { C := 125067215, D := 65691648, P := 138351863987, Q := 131701012800, lo := 561263, hi := 1122522, k := 30829289302595, N0 := 299404112455899802825726506277036201405, pe := [(5, 1), (7, 1), (17, 1), (549753442739, 1), (915319759517014486238741, 1)], hprime := hprime_3273, heq := rfl },
  { C := 125067215, D := 65691648, P := 24529459951, Q := 23350279680, lo := 561325, hi := 1122647, k := 5465354618815, N0 := 9411605293266189565802523402469816385, pe := [(5, 1), (7, 1), (13, 1), (37, 1), (43, 1), (47, 1), (557, 1), (4715189, 1), (350358721, 1), (300619423967, 1)], hprime := hprime_3274, heq := rfl },
  { C := 125067215, D := 65691648, P := 210223182331, Q := 200117332800, lo := 561468, hi := 1122933, k := 46827417530635, N0 := 691271964520934667046658959700938821365, pe := [(5, 1), (7, 1), (19, 2), (23, 1), (2334061867, 1), (1019139180477772351975739, 1)], hprime := hprime_3275, heq := rfl },
  { C := 125067215, D := 65691648, P := 210216363047, Q := 200110841280, lo := 561551, hi := 1123099, k := 46818982054775, N0 := 691227117682902808018339629420211647625, pe := [(5, 3), (7, 1), (23, 2), (3366823, 1), (3134772811, 1), (141491609231043959, 1)], hprime := hprime_3276, heq := rfl },
  { C := 125067215, D := 65691648, P := 52656841487, Q := 50125521600, lo := 561627, hi := 1123250, k := 11726051644895, N0 := 43370790907820878052416516412712643105, pe := [(5, 1), (7, 1), (7649, 1), (26591, 1), (6092421845508502242455549717, 1)], hprime := hprime_3277, heq := rfl },
  { C := 125067215, D := 65691648, P := 138334745257, Q := 131684716800, lo := 561745, hi := 1123488, k := 30798983123545, N0 := 299330024075336876994507831146500140455, pe := [(5, 1), (7, 1), (13, 1), (37, 1), (17780221210296220789694554864656973, 1)], hprime := hprime_3278, heq := rfl },
  { C := 125067215, D := 65691648, P := 210185676269, Q := 200081629440, lo := 561925, hi := 1123846, k := 46781022413405, N0 := 691025324914723411436198805277549976995, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (1123, 1), (1302928739298859, 1), (8756344928233261, 1)], hprime := hprime_3279, heq := rfl },
  { C := 125067215, D := 65691648, P := 138324474019, Q := 131674939200, lo := 562036, hi := 1124068, k := 30780799416115, N0 := 299285575447553814734455681543325255885, pe := [(5, 1), (7, 1), (3559, 1), (37334388593, 1), (64354765178964343336553, 1)], hprime := hprime_3280, heq := rfl },
  { C := 125067215, D := 65691648, P := 29482312267, Q := 28065038400, lo := 562054, hi := 1124105, k := 6560364539995, N0 := 13595989309005263764134675344181252005, pe := [(5, 1), (7, 1), (1712220809753263, 1), (226873096733433803161, 1)], hprime := hprime_3281, heq := rfl },
  { C := 125067215, D := 65691648, P := 69430340827, Q := 66092685120, lo := 562081, hi := 1124158, k := 15448822068715, N0 := 75402600670832896121204924463007844885, pe := [(5, 1), (7, 2), (307765717023807739270224181481664673, 1)], hprime := hprime_3282, heq := rfl },
  { C := 125067215, D := 65691648, P := 44770656881, Q := 42618441600, lo := 562299, hi := 1124596, k := 9957964257185, N0 := 31352679533900200813360405850195486815, pe := [(5, 1), (7, 1), (895790843825720023238868738577013909, 1)], hprime := hprime_3283, heq := rfl },
  { C := 125067215, D := 65691648, P := 52653347221, Q := 50122195200, lo := 562322, hi := 1124641, k := 11710772919685, N0 := 43365034901135696152305308933540168315, pe := [(5, 1), (7, 1), (182020123515453961, 1), (6806945151150341569, 1)], hprime := hprime_3284, heq := rfl },
  { C := 125067215, D := 65691648, P := 32401928417, Q := 30844302720, lo := 562335, hi := 1124667, k := 7206431816465, N0 := 16422128531511768789354836802678097135, pe := [(5, 1), (7, 1), (23, 1), (1061, 1), (3286809684591607, 1), (5849835109254641, 1)], hprime := hprime_3285, heq := rfl },
  { C := 125067215, D := 65691648, P := 210151579849, Q := 200049171840, lo := 562340, hi := 1124678, k := 46738845034105, N0 := 690801145279000386128832948178794748295, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (97, 1), (547, 1), (6997, 1), (15767, 1), (104347, 1), (41749657, 1), (634933757, 1)], hprime := hprime_3286, heq := rfl },
  { C := 125067215, D := 65691648, P := 34743051377, Q := 33072883200, lo := 562364, hi := 1124725, k := 7726715722145, N0 := 18880941538452159082869454329326773855, pe := [(5, 1), (7, 1), (88951, 1), (102539, 1), (11004691, 1), (28139411, 1), (190995368177, 1)], hprime := hprime_3287, heq := rfl },
  { C := 125067215, D := 65691648, P := 92070173303, Q := 87644175360, lo := 562409, hi := 1124814, k := 20474425225415, N0 := 132594543238757133569833812513538985785, pe := [(5, 1), (7, 1), (23, 1), (245621809, 1), (983892061, 1), (681577726188444313, 1)], hprime := hprime_3288, heq := rfl },
  { C := 125067215, D := 65691648, P := 210134531639, Q := 200032943040, lo := 562549, hi := 1125094, k := 46717756344455, N0 := 690689069099747940933707718205637293945, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (359, 1), (236021, 1), (1224577, 1), (116465463892123103873, 1)], hprime := hprime_3289, heq := rfl },
  { C := 125067215, D := 65691648, P := 6843694111, Q := 6514704000, lo := 562660, hi := 1125317, k := 1521209713135, N0 := 732603366027799164542429878562446865, pe := [(5, 1), (7, 1), (23, 1), (910066293202234987009229662810493, 1)], hprime := hprime_3290, heq := rfl },
  { C := 125067215, D := 65691648, P := 138300507797, Q := 131652124800, lo := 562714, hi := 1125425, k := 30738370765445, N0 := 299181874817677858073814577605095218555, pe := [(5, 1), (7, 1), (19, 1), (307, 1), (438865947491, 1), (3339207246654899170891, 1)], hprime := hprime_3291, heq := rfl },
  { C := 125067215, D := 65691648, P := 8068792663, Q := 7680909600, lo := 562902, hi := 1125801, k := 1792752198055, N0 := 1018368228371659630770065058809273945, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (257, 1), (9900565357, 1), (46296347108632511609, 1)], hprime := hprime_3292, heq := rfl },
  { C := 125067215, D := 65691648, P := 210100435219, Q := 200000485440, lo := 562966, hi := 1125928, k := 46675578965155, N0 := 690464944018461185460572655411762705245, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (19946986682607574330797996689636363, 1)], hprime := hprime_3293, heq := rfl },
  { C := 125067215, D := 65691648, P := 138290236559, Q := 131642347200, lo := 563005, hi := 1126007, k := 30720187058015, N0 := 299137437191281528910460066689787213985, pe := [(5, 1), (7, 1), (13, 1), (47, 1), (7496369, 1), (1865995353398412371673673769, 1)], hprime := hprime_3294, heq := rfl },
  { C := 125067215, D := 65691648, P := 210083387009, Q := 199984256640, lo := 563174, hi := 1126346, k := 46654490275505, N0 := 690352895116426875182562822591045570895, pe := [(5, 1), (7, 1), (23, 1), (170780339, 1), (10946427363869, 1), (458738298285829, 1)], hprime := hprime_3295, heq := rfl },
  { C := 125067215, D := 65691648, P := 138283389067, Q := 131635828800, lo := 563199, hi := 1126396, k := 30708064586395, N0 := 299107813940581764984339999194226357605, pe := [(5, 1), (7, 1), (206419, 1), (1728021390365029, 1), (23958572068728553, 1)], hprime := hprime_3296, heq := rfl },
  { C := 125067215, D := 65691648, P := 44767141459, Q := 42615095040, lo := 563276, hi := 1126549, k := 9939920285155, N0 := 31347755963714282571292302223294665245, pe := [(5, 1), (7, 1), (53849, 1), (8217145427, 1), (2024136503266046160109, 1)], hprime := hprime_3297, heq := rfl },
  { C := 125067215, D := 65691648, P := 138279965321, Q := 131632569600, lo := 563297, hi := 1126590, k := 30702003350585, N0 := 299093002865301219676114847380839273415, pe := [(5, 1), (7, 1), (23, 1), (7402383119716337, 1), (50192498406175461419, 1)], hprime := hprime_3298, heq := rfl },
  { C := 125067215, D := 65691648, P := 210062929157, Q := 199964782080, lo := 563425, hi := 1126847, k := 46629183847925, N0 := 690218448435961682212481797953258750475, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (2940521, 1), (1329158147, 1), (2580897839803386601, 1)], hprime := hprime_3299, heq := rfl },
  { C := 125067215, D := 65691648, P := 2139161807, Q := 2036328000, lo := 563549, hi := 1127094, k := 474741230495, N0 := 71577248688734094850793180104209505, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (14717939, 1), (355371995080749156280207, 1)], hprime := hprime_3300, heq := rfl },
  { C := 125067215, D := 65691648, P := 175516436413, Q := 167078741760, lo := 5635687, hi := 11271372, k := 3895063141165, N0 := 481861935252149376078735727275360462035, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (71, 1), (125856546977659, 1), (3940430371862145299, 1)], hprime := hprime_3301, heq := rfl },
  { C := 125067215, D := 65691648, P := 210049290589, Q := 199951799040, lo := 563592, hi := 1127182, k := 46612312896205, N0 := 690128824589576389543658554102051622195, pe := [(5, 1), (7, 1), (23, 1), (347, 1), (22699, 1), (3158851, 1), (34456324259333745742933, 1)], hprime := hprime_3302, heq := rfl },
  { C := 125067215, D := 65691648, P := 6754393259, Q := 6429696000, lo := 563606, hi := 1127209, k := 1498840112315, N0 := 713609157204157570711924800848847685, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (68190077133698764520967491719909, 1)], hprime := hprime_3303, heq := rfl },
  { C := 125067215, D := 65691648, P := 210039061663, Q := 199942061760, lo := 563718, hi := 1127433, k := 46599659682415, N0 := 690061610523597958930437276814987920785, pe := [(5, 1), (7, 1), (23, 1), (1831, 1), (15269, 1), (3542593, 1), (8655093971100790934431, 1)], hprime := hprime_3304, heq := rfl },
  { C := 125067215, D := 65691648, P := 52646358689, Q := 50115542400, lo := 563718, hi := 1127434, k := 11680215469265, N0 := 43353524033714402815505562320113234735, pe := [(5, 1), (7, 1), (29, 1), (59, 1), (431, 1), (1049, 1), (29469851393, 1), (54334496532037933, 1)], hprime := hprime_3305, heq := rfl },
  { C := 125067215, D := 65691648, P := 92049503891, Q := 87624499200, lo := 563740, hi := 1127478, k := 20421466329635, N0 := 132535015399444163607350364321949478365, pe := [(5, 1), (7, 1), (137, 1), (15454189, 1), (29794187, 1), (60029435985576727529, 1)], hprime := hprime_3306, heq := rfl },
  { C := 125067215, D := 65691648, P := 15658749151, Q := 14906001600, lo := 563781, hi := 1127560, k := 3473690089135, N0 := 3835322270267499028817619480064534865, pe := [(5, 1), (7, 1), (19, 1), (43, 1), (134125625818062564392992463020267, 1)], hprime := hprime_3307, heq := rfl },
  { C := 125067215, D := 65691648, P := 43016461303, Q := 40948508160, lo := 5639230, hi := 11278456, k := 954022214215, N0 := 28943856529289547541014219023841772985, pe := [(5, 1), (7, 1), (19, 2), (23, 1), (503, 1), (54437, 1), (3637400700060852439758287, 1)], hprime := hprime_3308, heq := rfl },
  { C := 125067215, D := 65691648, P := 210018603811, Q := 199922587200, lo := 563969, hi := 1127936, k := 46574353254835, N0 := 689927192211439626274156265215739033165, pe := [(5, 1), (7, 1), (23, 1), (12109, 1), (525571, 1), (134669022863756072085629327, 1)], hprime := hprime_3309, heq := rfl },
  { C := 125067215, D := 65691648, P := 138252575353, Q := 131606496000, lo := 564076, hi := 1128149, k := 30653513464105, N0 := 298974527464720936926350799299182855895, pe := [(5, 1), (7, 1), (1966747883, 1), (11198656491133, 1), (387839045371523, 1)], hprime := hprime_3310, heq := rfl },
  { C := 125067215, D := 65691648, P := 28632965861, Q := 27256521600, lo := 564134, hi := 1128265, k := 6347877846485, N0 := 12823908154250303566356209550168617515, pe := [(5, 1), (7, 1), (17, 1), (181, 1), (9091, 1), (947083, 1), (13830094874664086988709, 1)], hprime := hprime_3311, heq := rfl },
  { C := 125067215, D := 65691648, P := 92042614087, Q := 87617940480, lo := 564186, hi := 1128369, k := 20403813364375, N0 := 132515175756429646627191565359835762025, pe := [(5, 2), (7, 3), (443161, 1), (518729, 1), (570991, 1), (9212059, 1), (12780370747, 1)], hprime := hprime_3312, heq := rfl },
  { C := 125067215, D := 65691648, P := 10921108459, Q := 10396108800, lo := 564403, hi := 1128802, k := 2420038533115, N0 := 1865611318656072700962842272146554885, pe := [(5, 1), (7, 1), (24469, 1), (105378750810937, 1), (20672064749715187, 1)], hprime := hprime_3313, heq := rfl },
  { C := 125067215, D := 65691648, P := 209981097749, Q := 199886883840, lo := 564431, hi := 1128859, k := 46527958137605, N0 := 689680792644747957934311605733825004795, pe := [(5, 1), (7, 1), (23, 2), (655611233523049, 1), (56816964639698450897, 1)], hprime := hprime_3314, heq := rfl },
  { C := 125067215, D := 65691648, P := 138232032877, Q := 131586940800, lo := 564662, hi := 1129321, k := 30617146049245, N0 := 298885686316227151199404457400954174755, pe := [(5, 1), (7, 1), (59, 1), (103235771, 1), (76598665303, 1), (18303479333444479, 1)], hprime := hprime_3315, heq := rfl },
  { C := 125067215, D := 65691648, P := 13302826279, Q := 12663332640, lo := 564703, hi := 1129402, k := 2946244238455, N0 := 2768060427090349055031848279295959945, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (41, 1), (251, 1), (71713, 1), (284479903, 1), (963437850779353, 1)], hprime := hprime_3316, heq := rfl },
  { C := 125067215, D := 65691648, P := 138228609131, Q := 131583681600, lo := 564760, hi := 1129517, k := 30611084813435, N0 := 298870880741639972439528124931500530565, pe := [(5, 1), (7, 1), (39581, 1), (792317, 1), (4190212354649, 1), (64982107076983, 1)], hprime := hprime_3317, heq := rfl },
  { C := 125067215, D := 65691648, P := 209936772403, Q := 199844688960, lo := 564978, hi := 1129952, k := 46473127544515, N0 := 689389649893453343251186125150457018685, pe := [(5, 1), (7, 1), (23, 1), (21305113, 1), (40196203524137002810626815009, 1)], hprime := hprime_3318, heq := rfl },
  { C := 125067215, D := 65691648, P := 138211490401, Q := 131567385600, lo := 565250, hi := 1130496, k := 30580778634385, N0 := 298796858369397445188495281928165749615, pe := [(5, 1), (7, 1), (8537053096268498433957008055090449989, 1)], hprime := hprime_3319, heq := rfl },
  { C := 125067215, D := 65691648, P := 209909495267, Q := 199818722880, lo := 565315, hi := 1130626, k := 46439385641075, N0 := 689210515673910199168739689602194493325, pe := [(5, 2), (7, 1), (23, 1), (59, 1), (51047, 1), (127979767, 1), (444244909105045590383, 1)], hprime := hprime_3320, heq := rfl },
  { C := 125067215, D := 65691648, P := 209899266341, Q := 199808985600, lo := 565441, hi := 1130879, k := 46426732427285, N0 := 689143346342569509819587663645132916715, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (101, 1), (131, 1), (2437, 1), (15459355343249, 1), (90390025233359, 1)], hprime := hprime_3321, heq := rfl },
  { C := 125067215, D := 65691648, P := 13301860241, Q := 12662413008, lo := 565545, hi := 1131087, k := 2941643215553, N0 := 2767658406804692393899145018429058367, pe := [(7, 1), (17, 1), (23, 1), (13660284097, 1), (74024921938659249501103, 1)], hprime := hprime_3322, heq := rfl },
  { C := 125067215, D := 65691648, P := 209885627773, Q := 199796002560, lo := 565610, hi := 1131217, k := 46409861475565, N0 := 689053792325862642538579836504173007635, pe := [(5, 1), (7, 1), (23, 1), (855967443883059183277738927334376407, 1)], hprime := hprime_3323, heq := rfl },
  { C := 125067215, D := 65691648, P := 10919414257, Q := 10394496000, lo := 565683, hi := 1131364, k := 2414184531745, N0 := 1865032527935072696658189381957548255, pe := [(5, 1), (7, 1), (54617, 1), (975642083147880537801254649629, 1)], hprime := hprime_3324, heq := rfl },
  { C := 125067215, D := 65691648, P := 6598727411, Q := 6281513280, lo := 565747, hi := 1131491, k := 1458756240515, N0 := 681095643538840486251326353594530685, pe := [(5, 1), (7, 1), (19459875529681156750037895816986591, 1)], hprime := hprime_3325, heq := rfl },
  { C := 125067215, D := 65691648, P := 15423536497, Q := 14682096000, lo := 565761, hi := 1131519, k := 3409537770145, N0 := 3720965614671299607684932590277909855, pe := [(5, 1), (13, 2), (23, 1), (71, 1), (21383, 1), (126108432371827999266225581, 1)], hprime := hprime_3326, heq := rfl },
  { C := 125067215, D := 65691648, P := 172676204627, Q := 164375023680, lo := 56580673, hi := 113161343, k := 381687445475, N0 := 466392926013384171087329126200922064925, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (67, 1), (66118379, 1), (569235196039, 1), (2703014674403, 1)], hprime := hprime_3327, heq := rfl },
  { C := 125067215, D := 65691648, P := 209848121711, Q := 199760299200, lo := 566075, hi := 1132147, k := 46363466358335, N0 := 688807548784858705924635248734217609665, pe := [(5, 1), (7, 1), (23, 1), (47975359, 1), (1701815708563, 1), (10480240677782209, 1)], hprime := hprime_3328, heq := rfl },
  { C := 125067215, D := 65691648, P := 264500009, Q := 251784960, lo := 566106, hi := 1132209, k := 58434923225, N0 := 1094306824385531336434942080046375, pe := [(5, 3), (7, 1), (17, 1), (19, 1), (2348081, 1), (1648980264417992995031, 1)], hprime := hprime_3329, heq := rfl },
  { C := 125067215, D := 65691648, P := 10918849523, Q := 10393958400, lo := 566112, hi := 1132221, k := 2412233197955, N0 := 1864839617649513595753963189714450045, pe := [(5, 1), (7, 1), (101, 1), (64816709677507, 1), (8138888295253735441, 1)], hprime := hprime_3330, heq := rfl },
  { C := 125067215, D := 65691648, P := 92011609969, Q := 87588426240, lo := 566200, hi := 1132398, k := 20324375020705, N0 := 132425915740294996949366513347398777695, pe := [(5, 1), (7, 1), (9667279, 1), (25121357, 1), (132225971, 1), (117825916774429, 1)], hprime := hprime_3331, heq := rfl },
  { C := 125067215, D := 65691648, P := 44756595193, Q := 42605055360, lo := 566227, hi := 1132450, k := 9885788369065, N0 := 31332987572905334496922727683852898135, pe := [(5, 1), (7, 1), (127, 1), (241, 1), (1051, 1), (6701, 1), (4153083516111873202327373, 1)], hprime := hprime_3332, heq := rfl },
  { C := 125067215, D := 65691648, P := 209834483143, Q := 199747316160, lo := 566244, hi := 1132485, k := 46346595406615, N0 := 688718016589926346577319739315209956585, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (41, 1), (661, 1), (56606621, 1), (29352116001741968462303, 1)], hprime := hprime_3333, heq := rfl },
  { C := 125067215, D := 65691648, P := 209824254217, Q := 199737578880, lo := 566371, hi := 1132739, k := 46333942192825, N0 := 688650871262537615955229262852295861575, pe := [(5, 2), (7, 1), (23, 2), (2693, 1), (3821, 1), (12143, 1), (5211749, 1), (11423061177133451, 1)], hprime := hprime_3334, heq := rfl },
  { C := 125067215, D := 65691648, P := 138170405449, Q := 131528275200, lo := 566429, hi := 1132855, k := 30508043804665, N0 := 298619242080730272314788430258909667335, pe := [(5, 1), (7, 1), (19, 1), (35712670573709, 1), (12574010418064492827611, 1)], hprime := hprime_3335, heq := rfl },
  { C := 125067215, D := 65691648, P := 209793567439, Q := 199708367040, lo := 566753, hi := 1133502, k := 46295982551455, N0 := 688449454919968481229280919413310606945, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (65785901091253557690327847053350273, 1)], hprime := hprime_3336, heq := rfl },
  { C := 125067215, D := 65691648, P := 69388748131, Q := 66053090880, lo := 566848, hi := 1133692, k := 15309721315315, N0 := 75312285769635375135550132503798863885, pe := [(5, 1), (7, 1), (10151, 1), (87151, 1), (5960547676763, 1), (408066004682197, 1)], hprime := hprime_3337, heq := rfl },
  { C := 125067215, D := 65691648, P := 15422260823, Q := 14680881600, lo := 566858, hi := 1133713, k := 3402657535655, N0 := 3720350108501723964270948421570816345, pe := [(5, 1), (7, 1), (23, 1), (73, 1), (617, 1), (94111, 1), (1090283699168026804707179, 1)], hprime := hprime_3338, heq := rfl },
  { C := 125067215, D := 65691648, P := 209776519229, Q := 199692138240, lo := 566965, hi := 1133927, k := 46274893861805, N0 := 688337569681242980453963469507235392595, pe := [(5, 1), (7, 1), (23, 1), (19777, 1), (458131703, 1), (94374536991113268891809, 1)], hprime := hprime_3339, heq := rfl },
  { C := 125067215, D := 65691648, P := 138149862973, Q := 131508720000, lo := 567020, hi := 1134038, k := 30471676389805, N0 := 298530453738892805451990754062442010195, pe := [(5, 1), (7, 1), (2519981, 1), (3485441, 1), (5443741, 1), (178389028534518457, 1)], hprime := hprime_3340, heq := rfl },
  { C := 125067215, D := 65691648, P := 91997830361, Q := 87575308800, lo := 567101, hi := 1134198, k := 20289069090185, N0 := 132386254274804801033063018033668061815, pe := [(5, 1), (7, 1), (13669, 1), (276718443767032390357875522367961, 1)], hprime := hprime_3341, heq := rfl },
  { C := 125067215, D := 65691648, P := 15293215783, Q := 14558040000, lo := 567204, hi := 1134406, k := 3372125985655, N0 := 3658350874043910746491046893678814345, pe := [(5, 1), (7, 1), (179, 1), (5481653, 1), (106525293843890726232373741, 1)], hprime := hprime_3342, heq := rfl },
  { C := 125067215, D := 65691648, P := 69385282073, Q := 66049791360, lo := 567249, hi := 1134495, k := 15298129585865, N0 := 75304761970813271902417059398042753335, pe := [(5, 1), (7, 1), (967, 1), (18133, 1), (198571, 1), (617934491684440310843501, 1)], hprime := hprime_3343, heq := rfl },
  { C := 125067215, D := 65691648, P := 209745832451, Q := 199662926400, lo := 567347, hi := 1134691, k := 46236934220435, N0 := 688136199164400312388768993284349875565, pe := [(5, 1), (7, 1), (23, 2), (199, 1), (186765911427078767423064279888329, 1)], hprime := hprime_3344, heq := rfl },
  { C := 125067215, D := 65691648, P := 9318690863, Q := 8870722560, lo := 567370, hi := 1134738, k := 2054153001215, N0 := 1358305731020242777113045961494537985, pe := [(5, 1), (7, 1), (38808735172006936488944170328415371, 1)], hprime := hprime_3345, heq := rfl },
  { C := 125067215, D := 65691648, P := 122462258801, Q := 116575065600, lo := 5674503, hi := 11349004, k := 2699093908385, N0 := 234580315492392163339618470262151275615, pe := [(5, 1), (7, 1), (17, 1), (211, 1), (353, 1), (147142599327799, 1), (35973195330946001, 1)], hprime := hprime_3346, heq := rfl },
  { C := 125067215, D := 65691648, P := 91990940557, Q := 87568750080, lo := 567552, hi := 1135101, k := 20271416124925, N0 := 132366425769627057830413033203114793475, pe := [(5, 2), (7, 1), (23, 2), (43, 1), (33251838740336762230601971551191, 1)], hprime := hprime_3347, heq := rfl },
  { C := 125067215, D := 65691648, P := 209721964957, Q := 199640206080, lo := 567645, hi := 1135287, k := 46207410054925, N0 := 687979598018290000187286119429261023475, pe := [(5, 2), (7, 1), (23, 1), (421, 1), (6579919, 1), (61703106780406393100440801, 1)], hprime := hprime_3348, heq := rfl },
  { C := 125067215, D := 65691648, P := 138125896751, Q := 131485905600, lo := 567713, hi := 1135422, k := 30429247739135, N0 := 298426884025518972642051550509827844865, pe := [(5, 1), (7, 1), (103, 1), (5507, 1), (6691, 1), (508445798849, 1), (4418571690032501, 1)], hprime := hprime_3349, heq := rfl },
  { C := 125067215, D := 65691648, P := 209704916747, Q := 199623977280, lo := 567858, hi := 1135713, k := 46186321365275, N0 := 687867750967669888295930225536602257125, pe := [(5, 3), (7, 1), (13, 1), (19, 1), (23, 1), (526583, 1), (378414007, 1), (694445341524188591, 1)], hprime := hprime_3350, heq := rfl },
  { C := 125067215, D := 65691648, P := 138119049259, Q := 131479387200, lo := 567911, hi := 1135818, k := 30417125267515, N0 := 298397295979256754625363926815441004485, pe := [(5, 1), (7, 1), (17, 1), (48068816809301507, 1), (10433126791094539309, 1)], hprime := hprime_3351, heq := rfl },
  { C := 125067215, D := 65691648, P := 209694687821, Q := 199614240000, lo := 567986, hi := 1135969, k := 46173668151485, N0 := 687800647101652722747855152745397448515, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (619, 1), (5077, 1), (51343, 1), (7044732841, 1), (18333241591487, 1)], hprime := hprime_3352, heq := rfl },
  { C := 125067215, D := 65691648, P := 138115625513, Q := 131476128000, lo := 568010, hi := 1136017, k := 30411064031705, N0 := 298382502506194982271854996902640928295, pe := [(5, 1), (7, 1), (593, 1), (4053671, 1), (2302965649, 1), (1539978495096593771, 1)], hprime := hprime_3353, heq := rfl },
  { C := 125067215, D := 65691648, P := 138108778021, Q := 131469609600, lo := 568208, hi := 1136413, k := 30398941560085, N0 := 298352916660210110874506900945827463915, pe := [(5, 1), (7, 1), (59, 1), (144480831312450416888381065833330491, 1)], hprime := hprime_3354, heq := rfl },
  { C := 125067215, D := 65691648, P := 91980605851, Q := 87558912000, lo := 568230, hi := 1136458, k := 20244936677035, N0 := 132336685796319636470815259490175002965, pe := [(5, 1), (7, 1), (2549, 1), (8716767757861643, 1), (170171528244284257, 1)], hprime := hprime_3355, heq := rfl },
  { C := 125067215, D := 65691648, P := 69374883899, Q := 66039892800, lo := 568456, hi := 1136909, k := 15263354397515, N0 := 75282192829372522371329987364631010485, pe := [(5, 1), (7, 1), (1637, 1), (1941357731, 1), (676814987911889994637193, 1)], hprime := hprime_3356, heq := rfl },
  { C := 125067215, D := 65691648, P := 138098506783, Q := 131459832000, lo := 568506, hi := 1137009, k := 30380757852655, N0 := 298308540641579487052659166682573987345, pe := [(5, 1), (7, 1), (31, 1), (1117, 1), (1146641898540517, 1), (214661900104017013, 1)], hprime := hprime_3357, heq := rfl },
  { C := 125067215, D := 65691648, P := 138095083037, Q := 131456572800, lo := 568605, hi := 1137208, k := 30374696616845, N0 := 298293749368795061318489764507347287155, pe := [(5, 1), (7, 1), (43, 1), (127, 1), (1560644305693855449386505687118253, 1)], hprime := hprime_3358, heq := rfl },
  { C := 125067215, D := 65691648, P := 209643543191, Q := 199565553600, lo := 568627, hi := 1137250, k := 46110402082535, N0 := 687465176870559537858287503663765981465, pe := [(5, 1), (7, 1), (23, 1), (33581, 1), (43019, 1), (4854053, 1), (121785721763131701839, 1)], hprime := hprime_3359, heq := rfl },
  { C := 125067215, D := 65691648, P := 52621898827, Q := 50092257600, lo := 568663, hi := 1137324, k := 11573264392795, N0 := 43313248030205116002644466794758135205, pe := [(5, 1), (7, 1), (37, 1), (59, 1), (113, 1), (129734401, 1), (791491819, 1), (48856117063363, 1)], hprime := hprime_3360, heq := rfl },
  { C := 125067215, D := 65691648, P := 209629904623, Q := 199552570560, lo := 568798, hi := 1137593, k := 46093531130815, N0 := 687375731962725210245741265132567352385, pe := [(5, 1), (7, 1), (23, 1), (859, 1), (8975821, 1), (110746744309785046775299763, 1)], hprime := hprime_3361, heq := rfl },
  { C := 125067215, D := 65691648, P := 1029111389, Q := 979639920, lo := 568913, hi := 1137823, k := 226235764685, N0 := 16565802926229810068855172406718515, pe := [(5, 1), (7, 1), (23, 1), (10771, 1), (1910559574360853945734800013, 1)], hprime := hprime_3362, heq := rfl },
  { C := 125067215, D := 65691648, P := 209619675697, Q := 199542833280, lo := 568926, hi := 1137849, k := 46080877917025, N0 := 687308652100660003424727741835510025375, pe := [(5, 3), (7, 1), (23, 1), (19469, 1), (14237420192179, 1), (123208586214836173, 1)], hprime := hprime_3363, heq := rfl },
  { C := 125067215, D := 65691648, P := 209612856413, Q := 199536341760, lo := 569012, hi := 1138021, k := 46072442441165, N0 := 687263934011097741205193086114301162035, pe := [(5, 1), (7, 1), (23, 1), (661, 1), (727, 1), (16005037, 1), (111003103325730123744433, 1)], hprime := hprime_3364, heq := rfl },
  { C := 125067215, D := 65691648, P := 11608972429, Q := 11050905600, lo := 569195, hi := 1138387, k := 2550806042365, N0 := 2108022687605888898979402249259493635, pe := [(5, 1), (7, 1), (179, 1), (3662833, 1), (91862251816330427232160523, 1)], hprime := hprime_3365, heq := rfl },
  { C := 125067215, D := 65691648, P := 138074540561, Q := 131437017600, lo := 569202, hi := 1138401, k := 30338329201985, N0 := 298205009433059220081161698537493902015, pe := [(5, 1), (7, 1), (149, 1), (5147, 1), (11109805446919408138267502950643, 1)], hprime := hprime_3366, heq := rfl },
  { C := 125067215, D := 65691648, P := 44746048927, Q := 42595015680, lo := 569210, hi := 1138417, k := 9831656452975, N0 := 31318222661719596400305257656302177425, pe := [(5, 2), (7, 1), (37, 1), (43, 1), (1627, 1), (5842946311, 1), (11832307031741332973, 1)], hprime := hprime_3367, heq := rfl },
  { C := 125067215, D := 65691648, P := 209588988919, Q := 199513621440, lo := 569312, hi := 1138621, k := 46042918275655, N0 := 687107432154061440102010257894095074745, pe := [(5, 1), (7, 1), (23, 2), (311, 1), (6883, 1), (2530547, 1), (3390707, 1), (2020496490472079, 1)], hprime := hprime_3368, heq := rfl },
  { C := 125067215, D := 65691648, P := 138064269323, Q := 131427240000, lo := 569501, hi := 1138999, k := 30320145494555, N0 := 298160644415815329356011602962107305445, pe := [(5, 1), (7, 1), (1301, 1), (54323, 1), (634343, 1), (1710656309, 1), (111079602341027, 1)], hprime := hprime_3369, heq := rfl },
  { C := 125067215, D := 65691648, P := 209571940709, Q := 199497392640, lo := 569526, hi := 1139050, k := 46021829586005, N0 := 686995656024208478995154396597781140395, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (1015812337, 1), (64625107015752298850898619, 1)], hprime := hprime_3370, heq := rfl },
  { C := 125067215, D := 65691648, P := 10914331651, Q := 10389657600, lo := 569563, hi := 1139124, k := 2396622527635, N0 := 1863296694550976998071999532527936365, pe := [(5, 1), (7, 1), (293, 1), (1427599, 1), (77409413, 1), (92083009, 1), (17855287081, 1)], hprime := hprime_3371, heq := rfl },
  { C := 125067215, D := 65691648, P := 209558302141, Q := 199484409600, lo := 569698, hi := 1139393, k := 46004958634285, N0 := 686906241666858462489777402877315669715, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (11551, 1), (1040455834065052804152990275503, 1)], hprime := hprime_3372, heq := rfl },
  { C := 125067215, D := 65691648, P := 13899282203, Q := 13231115520, lo := 569736, hi := 1139470, k := 3051146079275, N0 := 3021846958957954079902516753046279125, pe := [(5, 3), (7, 1), (53, 1), (59, 1), (1104425769640624635169269223097, 1)], hprime := hprime_3373, heq := rfl },
  { C := 125067215, D := 65691648, P := 13297030051, Q := 12657814848, lo := 569796, hi := 1139588, k := 2918638101043, N0 := 2765648743314954439452389406843657677, pe := [(7, 1), (17, 1), (23, 1), (37, 1), (571, 1), (1313087, 1), (310453193, 1), (117326133460253, 1)], hprime := hprime_3374, heq := rfl },
  { C := 125067215, D := 65691648, P := 10913766917, Q := 10389120000, lo := 569998, hi := 1139993, k := 2394671193845, N0 := 1863103874061901949555734810474406155, pe := [(5, 1), (7, 1), (131, 1), (4518336689, 1), (89933012057265486651587, 1)], hprime := hprime_3375, heq := rfl },
  { C := 125067215, D := 65691648, P := 175478930351, Q := 167043038400, lo := 5702406, hi := 11404809, k := 3848668023935, N0 := 481656018350436100928194289673174152065, pe := [(5, 1), (7, 1), (23, 1), (8275997, 1), (2016976459, 1), (35844287898210348371, 1)], hprime := hprime_3376, heq := rfl },
  { C := 125067215, D := 65691648, P := 209507157511, Q := 199435723200, lo := 570343, hi := 1140684, k := 45941692565335, N0 := 686570989653510356937132931015206762665, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (29851, 1), (15247537, 1), (143219692543, 1), (221756439187, 1)], hprime := hprime_3377, heq := rfl },
  { C := 125067215, D := 65691648, P := 209500338227, Q := 199429231680, lo := 570430, hi := 1140856, k := 45933257089475, N0 := 686526295567900053444659824788145380925, pe := [(5, 2), (7, 1), (23, 1), (67, 1), (290383, 1), (8766884829640481687501409497, 1)], hprime := hprime_3378, heq := rfl },
  { C := 125067215, D := 65691648, P := 91946156831, Q := 87526118400, lo := 570505, hi := 1141007, k := 20156671850735, N0 := 132237576683941241790091777732090005265, pe := [(5, 1), (7, 2), (17, 1), (241, 1), (131741569674118186816726801325101, 1)], hprime := hprime_3379, heq := rfl },
  { C := 125067215, D := 65691648, P := 138026608117, Q := 131391388800, lo := 570601, hi := 1141198, k := 30253471900645, N0 := 297998000922813678311985191817881443355, pe := [(5, 1), (7, 1), (31, 1), (89, 1), (161267, 1), (19135865018654004162708842101, 1)], hprime := hprime_3380, heq := rfl },
  { C := 125067215, D := 65691648, P := 13296064013, Q := 12656895216, lo := 570654, hi := 1141304, k := 2914037078141, N0 := 2765246898204715918806390423076398979, pe := [(7, 1), (17, 1), (23, 1), (29, 1), (78839, 1), (441895940102031412274638057, 1)], hprime := hprime_3381, heq := rfl },
  { C := 125067215, D := 65691648, P := 138023184371, Q := 131388129600, lo := 570701, hi := 1141399, k := 30247410664835, N0 := 297983217350999965745504136724161559165, pe := [(5, 1), (7, 1), (13, 1), (10358367463, 1), (63225037375969148596441901, 1)], hprime := hprime_3382, heq := rfl },
  { C := 125067215, D := 65691648, P := 52611416029, Q := 50082278400, lo := 570811, hi := 1141619, k := 11527428217165, N0 := 43295992615589345399960196151338886835, pe := [(5, 1), (7, 2), (101, 1), (1749686506994922020608615726463483, 1)], hprime := hprime_3383, heq := rfl },
  { C := 125067215, D := 65691648, P := 209469651449, Q := 199400019840, lo := 570818, hi := 1141633, k := 45895297448105, N0 := 686325190185617656773827008886979774295, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (3332279, 1), (4827439424789939108417318137, 1)], hprime := hprime_3384, heq := rfl },
  { C := 125067215, D := 65691648, P := 175475520709, Q := 167039792640, lo := 5708551, hi := 11417099, k := 3844450286005, N0 := 481637300814275981253332481663352440395, pe := [(5, 1), (7, 1), (23, 2), (47, 1), (11447, 1), (82100621, 1), (588925574997029906837, 1)], hprime := hprime_3385, heq := rfl },
  { C := 125067215, D := 65691648, P := 209466241807, Q := 199396774080, lo := 570861, hi := 1141719, k := 45891079710175, N0 := 686302846961623043915986611374790728225, pe := [(5, 2), (7, 1), (23, 1), (617, 1), (29861034609067, 1), (9254647911226720451, 1)], hprime := hprime_3386, heq := rfl },
  { C := 125067215, D := 65691648, P := 91939267027, Q := 87519559680, lo := 570962, hi := 1141921, k := 20139018885475, N0 := 132217759316600272364950607033097184925, pe := [(5, 2), (7, 1), (1667, 1), (106911647, 1), (774786575611, 1), (5471533179389, 1)], hprime := hprime_3387, heq := rfl },
  { C := 125067215, D := 65691648, P := 209456012881, Q := 199387036800, lo := 570991, hi := 1141978, k := 45878426496385, N0 := 686235819471816656135834650610418815615, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (82102583, 1), (154969374321784366182837463, 1)], hprime := hprime_3388, heq := rfl },
  { C := 125067215, D := 65691648, P := 138012913133, Q := 131378352000, lo := 571002, hi := 1142000, k := 30229226957405, N0 := 297938868835836174665400499180575282595, pe := [(5, 1), (7, 1), (1847, 1), (4099, 1), (5133613, 1), (219023734858519657325953, 1)], hprime := hprime_3389, heq := rfl },
  { C := 125067215, D := 65691648, P := 44739018083, Q := 42588322560, lo := 571217, hi := 1142432, k := 9795568508915, N0 := 31308381320719776545755891255652278285, pe := [(5, 1), (7, 1), (178559, 1), (5009689685717290170716824491889, 1)], hprime := hprime_3390, heq := rfl },
  { C := 125067215, D := 65691648, P := 209435555029, Q := 199367562240, lo := 571250, hi := 1142497, k := 45853120068805, N0 := 686101774312002409145692272056553505595, pe := [(5, 1), (7, 1), (23, 1), (691, 1), (1031, 1), (228889267, 1), (60790477549, 1), (85979510053, 1)], hprime := hprime_3391, heq := rfl },
  { C := 125067215, D := 65691648, P := 209418506819, Q := 199351333440, lo := 571466, hi := 1142929, k := 45832031379155, N0 := 685990080013803852790182602217560531245, pe := [(5, 1), (7, 1), (23, 1), (32475939059, 1), (26239782890684461930707251, 1)], hprime := hprime_3392, heq := rfl },
  { C := 125067215, D := 65691648, P := 137995794403, Q := 131362056000, lo := 571504, hi := 1143004, k := 30198920778355, N0 := 297864961978154344929692862399842741645, pe := [(5, 1), (7, 1), (1156709, 1), (401134760858213, 1), (18341589227239591, 1)], hprime := hprime_3393, heq := rfl },
  { C := 125067215, D := 65691648, P := 209408277893, Q := 199341596160, lo := 571596, hi := 1143189, k := 45819378165365, N0 := 685923067799239620563615263858555197835, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (40739, 1), (294585126095464854121142108563, 1)], hprime := hprime_3394, heq := rfl },
  { C := 125067215, D := 65691648, P := 209398048967, Q := 199331858880, lo := 571726, hi := 1143449, k := 45806724951575, N0 := 685856058857941564527101773157842702825, pe := [(5, 2), (7, 1), (23, 1), (227, 1), (50707, 1), (2299598980999, 1), (6437558863726303, 1)], hprime := hprime_3395, heq := rfl },
  { C := 125067215, D := 65691648, P := 28622165723, Q := 27246240000, lo := 571786, hi := 1143570, k := 6260562968555, N0 := 12814235512587826399397785388409831445, pe := [(5, 1), (7, 2), (17, 1), (740220379, 1), (2464858189, 1), (1686260707462543, 1)], hprime := hprime_3396, heq := rfl },
  { C := 125067215, D := 65691648, P := 209384410399, Q := 199318875840, lo := 571899, hi := 1143796, k := 45789853999855, N0 := 685766718694624874996278659692014902545, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (359, 1), (30037168033638393507148788203029, 1)], hprime := hprime_3397, heq := rfl },
  { C := 125067215, D := 65691648, P := 137982099419, Q := 131349019200, lo := 571906, hi := 1143809, k := 30174675835115, N0 := 297805843092840920999145336187976836885, pe := [(5, 1), (7, 1), (1493, 1), (31079, 1), (85091, 1), (217773019, 1), (9895793557977997, 1)], hprime := hprime_3398, heq := rfl },
  { C := 125067215, D := 65691648, P := 7062082597, Q := 6722593920, lo := 571907, hi := 1143811, k := 1544372402965, N0 := 780105433696874875329335884011750635, pe := [(5, 1), (7, 1), (59, 1), (193, 1), (293, 1), (886247, 1), (5386039, 1), (1399535908077887, 1)], hprime := hprime_3399, heq := rfl },
  { C := 125067215, D := 65691648, P := 24518532877, Q := 23339877120, lo := 571949, hi := 1143894, k := 5361448259965, N0 := 9403221723650966523810003621536853635, pe := [(5, 1), (7, 1), (31, 1), (43, 1), (2035581047, 1), (99012513237843081640811, 1)], hprime := hprime_3400, heq := rfl },
  { C := 125067215, D := 65691648, P := 137975251927, Q := 131342500800, lo := 572108, hi := 1144212, k := 30162553363495, N0 := 297776285850461555653211100819617260505, pe := [(5, 1), (7, 1), (19, 1), (61, 1), (557, 1), (38377, 1), (734411, 1), (1007231, 1), (464241706712573, 1)], hprime := hprime_3401, heq := rfl },
  { C := 125067215, D := 65691648, P := 69343689377, Q := 66010197120, lo := 572111, hi := 1144219, k := 15159028832465, N0 := 75214505700280315292878096819105081135, pe := [(5, 1), (7, 1), (349342035031477, 1), (6151523898225515957393, 1)], hprime := hprime_3402, heq := rfl },
  { C := 125067215, D := 65691648, P := 32384069227, Q := 30827301120, lo := 572115, hi := 1144226, k := 7079341998715, N0 := 16404030030564891668334209746561514885, pe := [(5, 1), (7, 1), (23, 1), (1222271, 1), (3949819, 1), (4220947719616340376493, 1)], hprime := hprime_3403, heq := rfl },
  { C := 125067215, D := 65691648, P := 52604427497, Q := 50075625600, lo := 572252, hi := 1144501, k := 11496870766745, N0 := 43284490915760615770541796297256081255, pe := [(5, 1), (7, 1), (13, 2), (47, 1), (155696807308359978311691503020651, 1)], hprime := hprime_3404, heq := rfl },
  { C := 125067215, D := 65691648, P := 8063286599, Q := 7675668000, lo := 572284, hi := 1144566, k := 1762157976215, N0 := 1016978824226234442821864860326503785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (443, 1), (709, 1), (2731, 1), (80111, 1), (793328108655936541, 1)], hprime := hprime_3405, heq := rfl },
  { C := 125067215, D := 65691648, P := 15415882453, Q := 14674809600, lo := 572411, hi := 1144819, k := 3368256363205, N0 := 3717273341324934366457108949662868795, pe := [(5, 1), (19, 1), (23, 1), (73, 1), (359, 1), (397, 1), (124230947, 1), (263358569, 1), (4997904931, 1)], hprime := hprime_3406, heq := rfl },
  { C := 125067215, D := 65691648, P := 209333265769, Q := 199270189440, lo := 572551, hi := 1145099, k := 45726587930905, N0 := 685431744908901745598211238784797259495, pe := [(5, 1), (7, 1), (23, 1), (64890281, 1), (62752212079, 1), (209102699433913741, 1)], hprime := hprime_3407, heq := rfl },
  { C := 125067215, D := 65691648, P := 10910378513, Q := 10385894400, lo := 572621, hi := 1145239, k := 2382963191105, N0 := 1861947160652581114030056575262216895, pe := [(5, 1), (7, 1), (24971, 1), (2130410888805392671533329033407, 1)], hprime := hprime_3408, heq := rfl },
  { C := 125067215, D := 65691648, P := 209312807917, Q := 199250714880, lo := 572812, hi := 1145621, k := 45701281503325, N0 := 685297778307475727169361204029960071075, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (91193957, 1), (64379764047349304728216171, 1)], hprime := hprime_3409, heq := rfl },
  { C := 125067215, D := 65691648, P := 69336757261, Q := 66003598080, lo := 572930, hi := 1145857, k := 15135845373565, N0 := 75199468250251129584016613384947509635, pe := [(5, 1), (7, 1), (30677, 1), (70038016615753197680921130660893, 1)], hprime := hprime_3410, heq := rfl },
  { C := 125067215, D := 65691648, P := 91908262909, Q := 87490045440, lo := 573030, hi := 1146057, k := 20059580541805, N0 := 132128599540996586684704882204704232595, pe := [(5, 1), (7, 1), (229, 1), (17539, 1), (939914776085652636700912414207, 1)], hprime := hprime_3411, heq := rfl },
  { C := 125067215, D := 65691648, P := 209285530781, Q := 199224748800, lo := 573160, hi := 1146318, k := 45667539599885, N0 := 685119176539230576669007320897332592115, pe := [(5, 1), (7, 1), (23, 1), (77308669, 1), (137879867, 1), (3333288619, 1), (23953460939, 1)], hprime := hprime_3412, heq := rfl },
  { C := 125067215, D := 65691648, P := 209271892213, Q := 199211765760, lo := 573335, hi := 1146667, k := 45650668648165, N0 := 685029884383817804592307306419799755035, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (4597, 1), (21572119, 1), (128077111306081444016327, 1)], hprime := hprime_3413, heq := rfl },
  { C := 125067215, D := 65691648, P := 65236410647, Q := 62100265920, lo := 5734305, hi := 11468608, k := 1422829434215, N0 := 66568251462708595227885046312268319385, pe := [(5, 1), (7, 1), (89, 1), (21370225188670496060316226745511499, 1)], hprime := hprime_3414, heq := rfl },
  { C := 125067215, D := 65691648, P := 209254844003, Q := 199195536960, lo := 573553, hi := 1147103, k := 45629579958515, N0 := 684918277372717279971566907468615804685, pe := [(5, 1), (7, 1), (23, 1), (15263, 1), (214657441, 1), (259691074570539535865399, 1)], hprime := hprime_3415, heq := rfl },
  { C := 125067215, D := 65691648, P := 209251434361, Q := 199192291200, lo := 573597, hi := 1147191, k := 45625362220585, N0 := 684895957061585900444103443564476627415, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (23, 1), (857, 1), (3386366443, 1), (907635399989514243011, 1)], hprime := hprime_3416, heq := rfl },
  { C := 125067215, D := 65691648, P := 91897928203, Q := 87480207360, lo := 573723, hi := 1147443, k := 20033101093915, N0 := 132098886298497422391128262407509517285, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (13280149, 1), (129712097, 1), (1267221960183557723, 1)], hprime := hprime_3417, heq := rfl },
  { C := 125067215, D := 65691648, P := 137920471991, Q := 131290353600, lo := 573725, hi := 1147447, k := 30065573590535, N0 := 297539880718082951749885883574501673465, pe := [(5, 1), (7, 1), (31, 1), (274230304809293043087452427257605229, 1)], hprime := hprime_3418, heq := rfl },
  { C := 125067215, D := 65691648, P := 122445140071, Q := 116558769600, lo := 5738140, hi := 11476276, k := 2668787729335, N0 := 234514736684467287804023320196646894665, pe := [(5, 1), (7, 1), (13, 1), (224717, 1), (2293627111887956439706785488939, 1)], hprime := hprime_3419, heq := rfl },
  { C := 125067215, D := 65691648, P := 209213928299, Q := 199156587840, lo := 574078, hi := 1148153, k := 45578967103355, N0 := 684650457643092684369066890113093159045, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (31247, 1), (8742497, 1), (10126861, 1), (31357003, 1), (338081813, 1)], hprime := hprime_3420, heq := rfl },
  { C := 125067215, D := 65691648, P := 32380497389, Q := 30823900800, lo := 574113, hi := 1148223, k := 7053924035165, N0 := 16400411527795289435173239387171132835, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (131, 1), (5717, 1), (623311553, 1), (1179539467142880101, 1)], hprime := hprime_3421, heq := rfl },
  { C := 125067215, D := 65691648, P := 8496431189, Q := 8087990400, lo := 574232, hi := 1148460, k := 1850520989765, N0 := 1129173827807061680168737178077794235, pe := [(5, 1), (7, 2), (43, 1), (71, 1), (241, 1), (6263987352837676062128063611, 1)], hprime := hprime_3422, heq := rfl },
  { C := 125067215, D := 65691648, P := 137903353261, Q := 131274057600, lo := 574233, hi := 1148462, k := 30035267411485, N0 := 297466023366641420949317620889170092515, pe := [(5, 1), (7, 1), (673, 1), (335467811030141, 1), (37644662186203723253, 1)], hprime := hprime_3423, heq := rfl },
  { C := 125067215, D := 65691648, P := 44728471817, Q := 42578282880, lo := 574256, hi := 1148509, k := 9741436592825, N0 := 31293622208906055078725262081253301575, pe := [(5, 2), (7, 2), (21839, 1), (1169733689641768193345373034433, 1)], hprime := hprime_3424, heq := rfl },
  { C := 125067215, D := 65691648, P := 52593944699, Q := 50065646400, lo := 574428, hi := 1148853, k := 11451034591115, N0 := 43267241230890197484970867378426912885, pe := [(5, 1), (7, 1), (3559469, 1), (347300929523799336241050620419, 1)], hprime := hprime_3425, heq := rfl },
  { C := 125067215, D := 65691648, P := 209183241521, Q := 199127376000, lo := 574472, hi := 1148941, k := 45541007461985, N0 := 684449627215169087662757277508525978015, pe := [(5, 1), (7, 1), (23, 1), (1170033539, 1), (3934717327, 1), (184685909373583391, 1)], hprime := hprime_3426, heq := rfl },
  { C := 125067215, D := 65691648, P := 8178421249, Q := 7785267840, lo := 574524, hi := 1149045, k := 1780352749105, N0 := 1046228789212153208744856503738233295, pe := [(5, 1), (7, 1), (10887132967, 1), (166162143967, 1), (16523917110733, 1)], hprime := hprime_3427, heq := rfl },
  { C := 125067215, D := 65691648, P := 209169602953, Q := 199114392960, lo := 574647, hi := 1149292, k := 45524136510265, N0 := 684360378703305331453441898474897652935, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (863, 1), (26624193304363205967737573057857, 1)], hprime := hprime_3428, heq := rfl },
  { C := 125067215, D := 65691648, P := 10907554843, Q := 10383206400, lo := 574826, hi := 1149649, k := 2373206522155, N0 := 1860983507189626133388540315942405845, pe := [(5, 1), (7, 1), (37, 1), (167, 1), (11243, 1), (45777758519, 1), (16719356191126769, 1)], hprime := hprime_3429, heq := rfl },
  { C := 125067215, D := 65691648, P := 11229871013, Q := 10690028160, lo := 575237, hi := 1150471, k := 2441588476565, N0 := 1972591916277303418931863543055414635, pe := [(5, 1), (7, 1), (37, 1), (109, 1), (13974651385195731068200655613017, 1)], hprime := hprime_3430, heq := rfl },
  { C := 125067215, D := 65691648, P := 137869115801, Q := 131241465600, lo := 575251, hi := 1150499, k := 29974655053385, N0 := 297318336167225192089925192238174130615, pe := [(5, 1), (7, 1), (5477, 1), (1550996823950677858524871239407257, 1)], hprime := hprime_3431, heq := rfl },
  { C := 125067215, D := 65691648, P := 209118458323, Q := 199065706560, lo := 575306, hi := 1150610, k := 45460870441315, N0 := 684025748610530702011028481688428041885, pe := [(5, 1), (7, 1), (23, 2), (24181, 1), (552001, 1), (841946429, 1), (3287381848647791, 1)], hprime := hprime_3432, heq := rfl },
  { C := 125067215, D := 65691648, P := 209101410113, Q := 199049477760, lo := 575527, hi := 1151050, k := 45439781751665, N0 := 683914223431084582141634274194565051535, pe := [(5, 1), (7, 1), (23, 1), (2843, 1), (4937, 1), (277169, 1), (218384149473929667912353, 1)], hprime := hprime_3433, heq := rfl },
  { C := 125067215, D := 65691648, P := 209098000471, Q := 199046232000, lo := 575571, hi := 1151138, k := 45435564013735, N0 := 683891919486284083564440048581890066265, pe := [(5, 1), (7, 1), (23, 1), (23582393, 1), (36024977596042402675254349261, 1)], hprime := hprime_3434, heq := rfl },
  { C := 125067215, D := 65691648, P := 6831961733, Q := 6503535360, lo := 575657, hi := 1151310, k := 1484316462965, N0 := 730093635985975260055164435977220235, pe := [(5, 1), (7, 1), (281, 1), (1373, 1), (227758182752803, 1), (237388497872039, 1)], hprime := hprime_3435, heq := rfl },
  { C := 125067215, D := 65691648, P := 137851997071, Q := 131225169600, lo := 575762, hi := 1151520, k := 29944348874335, N0 := 297244506319250494031101026272509749665, pe := [(5, 1), (7, 1), (367, 1), (2562463, 1), (9030714756297669841146368539, 1)], hprime := hprime_3436, heq := rfl },
  { C := 125067215, D := 65691648, P := 175448243573, Q := 167013826560, lo := 5758202, hi := 11516401, k := 3810708382565, N0 := 481487573618059728614653408217950100635, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (227, 1), (307, 1), (66571, 1), (1963127, 1), (379616770373678543, 1)], hprime := hprime_3437, heq := rfl },
  { C := 125067215, D := 65691648, P := 20387601739, Q := 19407528000, lo := 576125, hi := 1152246, k := 4425826401115, N0 := 6501596224390335650401909230616478885, pe := [(5, 1), (7, 1), (937, 1), (3967, 1), (8803, 1), (5677007356110911077083403, 1)], hprime := hprime_3438, heq := rfl },
  { C := 125067215, D := 65691648, P := 7490569169, Q := 7130471040, lo := 5763797, hi := 11527592, k := 162536053505, N0 := 877640529771457247266203220200432895, pe := [(5, 1), (7, 1), (23, 1), (30197, 1), (36104138919293625987123611687, 1)], hprime := hprime_3439, heq := rfl },
  { C := 125067215, D := 65691648, P := 175444833931, Q := 167010580800, lo := 5764470, hi := 11528938, k := 3806490644635, N0 := 481468859355165785129845447866421227365, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (79, 2), (101, 1), (23142640521670518287961051653, 1)], hprime := hprime_3440, heq := rfl },
  { C := 125067215, D := 65691648, P := 209029807631, Q := 198981316800, lo := 576453, hi := 1152903, k := 45351209255135, N0 := 683445916966484889788478648355223256865, pe := [(5, 1), (7, 1), (23, 1), (849001139088801105327302668764252493, 1)], hprime := hprime_3441, heq := rfl },
  { C := 125067215, D := 65691648, P := 137828030849, Q := 131202355200, lo := 576478, hi := 1152954, k := 29901920223665, N0 := 297141159934027343084123888083593248335, pe := [(5, 1), (7, 1), (17, 2), (37, 1), (59, 1), (42179, 1), (219433, 1), (41128051, 1), (35351418303059, 1)], hprime := hprime_3442, heq := rfl },
  { C := 125067215, D := 65691648, P := 209026397989, Q := 198978071040, lo := 576497, hi := 1152992, k := 45346991517205, N0 := 683423620659305468988076733945231561195, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (6180988873802663, 1), (547220578950867323, 1)], hprime := hprime_3443, heq := rfl },
  { C := 125067215, D := 65691648, P := 52583461901, Q := 50055667200, lo := 576622, hi := 1153240, k := 11405198415485, N0 := 43249994983866990589667943494351792515, pe := [(5, 1), (7, 1), (19, 1), (1376447, 1), (47250338328976886873972963653, 1)], hprime := hprime_3444, heq := rfl },
  { C := 125067215, D := 65691648, P := 209009349779, Q := 198961842240, lo := 576718, hi := 1153434, k := 45325902827555, N0 := 683312144578851991969490241325761146845, pe := [(5, 1), (7, 1), (23, 1), (461, 1), (265079, 1), (5715903650131, 1), (1215240153031561, 1)], hprime := hprime_3445, heq := rfl },
  { C := 125067215, D := 65691648, P := 91853144477, Q := 87437575680, lo := 576747, hi := 1153490, k := 19918356819725, N0 := 131970167525501859547660132275741970675, pe := [(5, 2), (7, 1), (13, 2), (22679, 1), (196755605308789370570582901011, 1)], hprime := hprime_3446, heq := rfl },
  { C := 125067215, D := 65691648, P := 18438964891, Q := 17552566080, lo := 576753, hi := 1153503, k := 3998448051115, N0 := 5318152490235474177933439326337408085, pe := [(5, 1), (7, 2), (21706744858103976236463017658520033, 1)], hprime := hprime_3447, heq := rfl },
  { C := 125067215, D := 65691648, P := 209005940137, Q := 198958596480, lo := 576763, hi := 1153522, k := 45321685089625, N0 := 683289850453850021962457558687964676775, pe := [(5, 2), (7, 1), (23, 1), (131, 1), (35393, 1), (125933822491, 1), (290742170012287087, 1)], hprime := hprime_3448, heq := rfl },
  { C := 125067215, D := 65691648, P := 69302096681, Q := 65970602880, lo := 577063, hi := 1154123, k := 15019928079065, N0 := 75124303550360802722830669052725540135, pe := [(5, 1), (7, 1), (13, 1), (165108359451342423566660811104891297, 1)], hprime := hprime_3449, heq := rfl },
  { C := 125067215, D := 65691648, P := 208975253359, Q := 198929384640, lo := 577161, hi := 1154320, k := 45283725448255, N0 := 683089219695163172849432653239260638145, pe := [(5, 1), (7, 1), (23, 1), (154877, 1), (258836293, 1), (63575310803, 1), (332951487983, 1)], hprime := hprime_3450, heq := rfl },
  { C := 125067215, D := 65691648, P := 6605271667, Q := 6287742720, lo := 577194, hi := 1154385, k := 1431243507715, N0 := 682447236134475571041138419863205885, pe := [(5, 1), (7, 1), (1142783, 1), (1336529, 1), (125965951, 1), (101345788827823, 1)], hprime := hprime_3451, heq := rfl },
  { C := 125067215, D := 65691648, P := 91846254673, Q := 87431016960, lo := 577215, hi := 1154427, k := 19900703854465, N0 := 131950370206267082922034827013557956735, pe := [(5, 1), (7, 1), (394259, 1), (9562268907804049254209240047319, 1)], hprime := hprime_3452, heq := rfl },
  { C := 125067215, D := 65691648, P := 208944566581, Q := 198900172800, lo := 577561, hi := 1155119, k := 45245765806885, N0 := 682888618395871909446892376715192145115, pe := [(5, 1), (7, 1), (23, 1), (307, 1), (12941, 1), (213524533350128305149251321689, 1)], hprime := hprime_3453, heq := rfl },
  { C := 125067215, D := 65691648, P := 15289368917, Q := 14554377600, lo := 577572, hi := 1155142, k := 3310759813445, N0 := 3656510541613231194709388662526074555, pe := [(5, 1), (7, 2), (59, 1), (277, 1), (11549, 1), (4428030968269, 1), (17857223483633, 1)], hprime := hprime_3454, heq := rfl },
  { C := 125067215, D := 65691648, P := 137790369643, Q := 131166504000, lo := 577609, hi := 1155215, k := 29835246629755, N0 := 296978794776110039386547735742399450245, pe := [(5, 1), (7, 1), (2089, 1), (2821537, 1), (23354504632793, 1), (61639988123543, 1)], hprime := hprime_3455, heq := rfl },
  { C := 125067215, D := 65691648, P := 208937747297, Q := 198893681280, lo := 577650, hi := 1155296, k := 45237330331025, N0 := 682844044330021399589727017958868171375, pe := [(5, 3), (7, 1), (23, 1), (683, 1), (1657, 1), (38593, 1), (776844124343663344045817, 1)], hprime := hprime_3456, heq := rfl },
  { C := 125067215, D := 65691648, P := 137786945897, Q := 131163244800, lo := 577712, hi := 1155421, k := 29829185393945, N0 := 296964036507485812942471249630773390055, pe := [(5, 1), (7, 1), (113, 1), (1181, 1), (1723, 1), (6294026759, 1), (5862645171219894613, 1)], hprime := hprime_3457, heq := rfl },
  { C := 125067215, D := 65691648, P := 22928102369, Q := 21825901440, lo := 578040, hi := 1156078, k := 4960832613905, N0 := 8222879643756155633066824279661056495, pe := [(5, 1), (7, 1), (4643, 1), (40353090727, 1), (1253950525488644114737, 1)], hprime := hprime_3458, heq := rfl },
  { C := 125067215, D := 65691648, P := 32373353713, Q := 30817100160, lo := 578153, hi := 1156303, k := 7003088108065, N0 := 16393175719675858159894453720223303135, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (103, 1), (20770585535929, 1), (500988374783705519, 1)], hprime := hprime_3459, heq := rfl },
  { C := 125067215, D := 65691648, P := 208896831593, Q := 198854732160, lo := 578183, hi := 1156364, k := 45186717475865, N0 := 682576630485402651553904110231657487335, pe := [(5, 1), (7, 1), (23, 1), (41199937, 1), (20580645065211877638976016731, 1)], hprime := hprime_3460, heq := rfl },
  { C := 125067215, D := 65691648, P := 69291698507, Q := 65960704320, lo := 578315, hi := 1156627, k := 14985152890715, N0 := 75101761469226775211489364425592862885, pe := [(5, 1), (7, 1), (101171393, 1), (7588149307313, 1), (2795042922278279, 1)], hprime := hprime_3461, heq := rfl },
  { C := 125067215, D := 65691648, P := 208886602667, Q := 198844994880, lo := 578317, hi := 1156631, k := 45174064262075, N0 := 682509785207413405020083002445586912325, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (97, 1), (36389, 1), (1300573, 1), (696932213617851090569, 1)], hprime := hprime_3462, heq := rfl },
  { C := 125067215, D := 65691648, P := 44714410129, Q := 42564896640, lo := 578361, hi := 1156719, k := 9669260704705, N0 := 31273948805901641976965474644996293695, pe := [(5, 1), (7, 1), (23, 1), (881, 1), (49331, 1), (6228667, 1), (7006561, 1), (20482878670307, 1)], hprime := hprime_3463, heq := rfl },
  { C := 125067215, D := 65691648, P := 13287369671, Q := 12648618528, lo := 578501, hi := 1156999, k := 2872627872023, N0 := 2761631606028205286642681647418392297, pe := [(7, 1), (13, 1), (17, 1), (23, 1), (29, 1), (20149, 1), (132829977765584722326168797, 1)], hprime := hprime_3464, heq := rfl },
  { C := 125067215, D := 65691648, P := 137759555929, Q := 131137171200, lo := 578537, hi := 1157072, k := 29780695507465, N0 := 296845983560156081105896527163205164535, pe := [(5, 1), (7, 1), (29, 1), (1987, 1), (147186259236840488349590826660587, 1)], hprime := hprime_3465, heq := rfl },
  { C := 125067215, D := 65691648, P := 137756132183, Q := 131133912000, lo := 578641, hi := 1157279, k := 29774634271655, N0 := 296831228591947874590829332657939168345, pe := [(5, 1), (7, 1), (13, 1), (10903, 1), (59834570904861929238314151394553, 1)], hprime := hprime_3466, heq := rfl },
  { C := 125067215, D := 65691648, P := 208855915889, Q := 198815783040, lo := 578718, hi := 1157434, k := 45136104620705, N0 := 682309269013042722558942765037132217695, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (2729, 1), (16985251, 1), (445990932701768247563041, 1)], hprime := hprime_3467, heq := rfl },
  { C := 125067215, D := 65691648, P := 52572979103, Q := 50045688000, lo := 578833, hi := 1157663, k := 11359362239855, N0 := 43232752174690995084633024645030720145, pe := [(5, 1), (7, 1), (17, 2), (439, 1), (7753, 1), (136217, 1), (2251891, 1), (4093869697935727, 1)], hprime := hprime_3468, heq := rfl },
  { C := 125067215, D := 65691648, P := 10902472237, Q := 10378368000, lo := 578842, hi := 1157680, k := 2355644518045, N0 := 1859249559531695534949541340493721955, pe := [(5, 1), (7, 1), (13, 1), (174773, 1), (1685777, 1), (919591609, 1), (15081926694409, 1)], hprime := hprime_3469, heq := rfl },
  { C := 125067215, D := 65691648, P := 208845686963, Q := 198806045760, lo := 578852, hi := 1157702, k := 45123451406915, N0 := 682242436828118180785337047884232996285, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (79, 1), (10169621189963, 1), (62052896852767437493, 1)], hprime := hprime_3470, heq := rfl },
  { C := 125067215, D := 65691648, P := 91822140359, Q := 87408061440, lo := 578861, hi := 1157718, k := 19838918476055, N0 := 131881091283673977198730513434052378345, pe := [(5, 1), (7, 1), (1115541348473, 1), (3377760210046343908649179, 1)], hprime := hprime_3471, heq := rfl },
  { C := 125067215, D := 65691648, P := 208842277321, Q := 198802800000, lo := 578897, hi := 1157791, k := 45119233668985, N0 := 682220160160535817125258219423998331015, pe := [(5, 1), (7, 1), (23, 1), (571, 1), (203657, 1), (130262581, 1), (55946579489785151989, 1)], hprime := hprime_3472, heq := rfl },
  { C := 125067215, D := 65691648, P := 208835458037, Q := 198796308480, lo := 578986, hi := 1157970, k := 45110798193125, N0 := 682175607916459815201785178389626613275, pe := [(5, 2), (7, 1), (23, 1), (169484623084834736696095696494317171, 1)], hprime := hprime_3473, heq := rfl },
  { C := 125067215, D := 65691648, P := 8328290353, Q := 7927920000, lo := 5791046, hi := 11582089, k := 179863243105, N0 := 1084922581551769508073929910223156895, pe := [(5, 1), (7, 1), (13, 3), (599, 1), (17895653, 1), (1316213299956428995483, 1)], hprime := hprime_3474, heq := rfl },
  { C := 125067215, D := 65691648, P := 69284766391, Q := 65954105280, lo := 579153, hi := 1158304, k := 14961969431815, N0 := 75086735294325390344188617410718235385, pe := [(5, 1), (7, 2), (5322059, 1), (7263391, 1), (79185517, 1), (100122635455301, 1)], hprime := hprime_3475, heq := rfl },
  { C := 125067215, D := 65691648, P := 208821819469, Q := 198783325440, lo := 579165, hi := 1158327, k := 45093927241405, N0 := 682086507792662712941577559865273628995, pe := [(5, 1), (7, 1), (23, 1), (219361, 1), (3862639357226557130416024340519, 1)], hprime := hprime_3476, heq := rfl },
  { C := 125067215, D := 65691648, P := 10901907503, Q := 10377830400, lo := 579292, hi := 1158580, k := 2353693184255, N0 := 1859056948567749942005186715549183745, pe := [(5, 1), (7, 1), (19, 1), (359, 1), (29399, 1), (1763137, 1), (8514697, 1), (17643664230497, 1)], hprime := hprime_3477, heq := rfl },
  { C := 125067215, D := 65691648, P := 208801361617, Q := 198763850880, lo := 579434, hi := 1158864, k := 45068620813825, N0 := 681952868517854313518112290939720280575, pe := [(5, 2), (7, 1), (23, 1), (59, 1), (5443, 1), (152197, 1), (3466506651308638069441787, 1)], hprime := hprime_3478, heq := rfl },
  { C := 125067215, D := 65691648, P := 208791132691, Q := 198754113600, lo := 579568, hi := 1159133, k := 45055967600035, N0 := 681886053790349378091460427964382863965, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (22817, 1), (26638339545451, 1), (37665914044090447, 1)], hprime := hprime_3479, heq := rfl },
  { C := 125067215, D := 65691648, P := 52569484837, Q := 50042361600, lo := 579574, hi := 1159145, k := 11344083514645, N0 := 43227005335598376891903163925202373355, pe := [(5, 1), (7, 1), (127, 1), (9724860592935517860945593683960039, 1)], hprime := hprime_3480, heq := rfl },
  { C := 125067215, D := 65691648, P := 137718470977, Q := 131098060800, lo := 579781, hi := 1159559, k := 29707960677745, N0 := 296668948144708415737824998213320346255, pe := [(5, 1), (7, 1), (287977, 1), (29433793883808023928282466825309, 1)], hprime := hprime_3481, heq := rfl },
  { C := 125067215, D := 65691648, P := 137715047231, Q := 131094801600, lo := 579885, hi := 1159767, k := 29701899441935, N0 := 296654197577054902461436859183201102065, pe := [(5, 1), (7, 1), (19, 1), (61, 1), (12941, 1), (8360378826077, 1), (67593544953579893, 1)], hprime := hprime_3482, heq := rfl },
  { C := 125067215, D := 65691648, P := 208760445913, Q := 198724901760, lo := 579971, hi := 1159940, k := 45018007958665, N0 := 681685629247431628951827924988127644535, pe := [(5, 1), (7, 1), (23, 1), (313, 1), (2705477464121729720206488698780099, 1)], hprime := hprime_3483, heq := rfl },
  { C := 125067215, D := 65691648, P := 91804915849, Q := 87391664640, lo := 580042, hi := 1160082, k := 19794786062905, N0 := 131831617476801389745307675008823127495, pe := [(5, 1), (7, 1), (395657, 1), (9519906490203194740127193504101, 1)], hprime := hprime_3484, heq := rfl },
  { C := 125067215, D := 65691648, P := 208753626629, Q := 198718410240, lo := 580061, hi := 1160119, k := 45009572482805, N0 := 681641094460775233375308738131317731595, pe := [(5, 1), (7, 1), (23, 1), (709, 1), (2843448931, 1), (420018303960174628286401, 1)], hprime := hprime_3485, heq := rfl },
  { C := 125067215, D := 65691648, P := 208743397703, Q := 198708672960, lo := 580196, hi := 1160389, k := 44996919269015, N0 := 681574295008512453502241497561346894185, pe := [(5, 1), (7, 1), (23, 1), (846676142867717333543157139827760117, 1)], hprime := hprime_3486, heq := rfl },
  { C := 125067215, D := 65691648, P := 10900213301, Q := 10376217600, lo := 580646, hi := 1161288, k := 2347839182885, N0 := 1858479175540235864764097154175281115, pe := [(5, 1), (7, 2), (7585629287919330060261621037450127, 1)], hprime := hprime_3487, heq := rfl },
  { C := 125067215, D := 65691648, P := 8058468793, Q := 7671081600, lo := 580765, hi := 1161527, k := 1735388032105, N0 := 1015763873632112761457162173289599895, pe := [(5, 1), (7, 1), (13, 1), (6961, 1), (93164569, 1), (3442381136111695030441, 1)], hprime := hprime_3488, heq := rfl },
  { C := 125067215, D := 65691648, P := 137684233517, Q := 131065468800, lo := 580822, hi := 1161641, k := 29647348319645, N0 := 296521458970253382618990065943928224355, pe := [(5, 1), (7, 1), (6579623, 1), (9684019, 1), (132963194606567140155469, 1)], hprime := hprime_3489, heq := rfl },
  { C := 125067215, D := 65691648, P := 69270902159, Q := 65940907200, lo := 580837, hi := 1161672, k := 14915602514015, N0 := 75056687454573740946211417948682157985, pe := [(5, 1), (7, 1), (79, 1), (137, 1), (457, 1), (2141, 1), (2939, 1), (68903492765257182874939, 1)], hprime := hprime_3490, heq := rfl },
  { C := 125067215, D := 65691648, P := 208671795221, Q := 198640512000, lo := 581141, hi := 1162278, k := 44908346772485, N0 := 681106790494125927712278548003750507515, pe := [(5, 1), (7, 1), (17, 2), (23, 1), (52462147, 1), (149201841629, 1), (374025526752089, 1)], hprime := hprime_3491, heq := rfl },
  { C := 125067215, D := 65691648, P := 208668385579, Q := 198637266240, lo := 581186, hi := 1162369, k := 44904129034555, N0 := 681084532375051895795838189607175259845, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (2555785403, 1), (65321312471, 1), (266730235549607, 1)], hprime := hprime_3492, heq := rfl },
  { C := 125067215, D := 65691648, P := 208658156653, Q := 198627528960, lo := 581321, hi := 1162639, k := 44891475820765, N0 := 681017760200007250839886346189644742435, pe := [(5, 1), (7, 1), (23, 1), (845984795279512112844579312036825767, 1)], hprime := hprime_3493, heq := rfl },
  { C := 125067215, D := 65691648, P := 208651337369, Q := 198621037440, lo := 581411, hi := 1162820, k := 44883040344905, N0 := 680973247235125363197059477054787085495, pe := [(5, 1), (7, 1), (23, 1), (290850611, 1), (2908467328854822945844614569, 1)], hprime := hprime_3494, heq := rfl },
  { C := 125067215, D := 65691648, P := 208647927727, Q := 198617791680, lo := 581456, hi := 1162910, k := 44878822606975, N0 := 680950991298228782073988350430407063425, pe := [(5, 2), (7, 1), (23, 2), (47, 1), (397, 1), (388891117163, 1), (1013691366516247487, 1)], hprime := hprime_3495, heq := rfl },
  { C := 125067215, D := 65691648, P := 25096334971, Q := 23889902400, lo := 581581, hi := 1163160, k := 5396900234635, N0 := 9851634926763597578383540387567221365, pe := [(5, 1), (7, 2), (13, 2), (6217, 1), (12823, 1), (2984592278969328569531863, 1)], hprime := hprime_3496, heq := rfl },
  { C := 125067215, D := 65691648, P := 13029386269, Q := 12403036800, lo := 581699, hi := 1163394, k := 2801370221965, N0 := 2655434683785860020321458189925266035, pe := [(5, 1), (7, 1), (17, 1), (281, 1), (15882261334285475165653627141513, 1)], hprime := hprime_3497, heq := rfl },
  { C := 125067215, D := 65691648, P := 137646572311, Q := 131029617600, lo := 581972, hi := 1163941, k := 29580674725735, N0 := 296359263233691768610557549395884378265, pe := [(5, 1), (7, 1), (47, 1), (180157606828991956602162644009656157, 1)], hprime := hprime_3498, heq := rfl },
  { C := 125067215, D := 65691648, P := 208607012023, Q := 198578842560, lo := 581999, hi := 1163995, k := 44828209751815, N0 := 680683948423776668910934843976384731385, pe := [(5, 1), (7, 1), (23, 1), (168074429, 1), (248747711, 1), (20225016822143642903, 1)], hprime := hprime_3499, heq := rfl },
  { C := 125067215, D := 65691648, P := 91773911731, Q := 87362150400, lo := 582183, hi := 1164363, k := 19715347719235, N0 := 131742588013887957261915075519687416765, pe := [(5, 1), (7, 1), (37, 1), (1699, 1), (59877415065363435344395215682033, 1)], hprime := hprime_3500, heq := rfl },
  { C := 125067215, D := 65691648, P := 208579734887, Q := 198552876480, lo := 582361, hi := 1164719, k := 44794467848375, N0 := 680505948936507937380488929969639518025, pe := [(5, 2), (7, 1), (23, 1), (677, 1), (244339, 1), (165518299, 1), (6175022808876176413, 1)], hprime := hprime_3501, heq := rfl },
  { C := 125067215, D := 65691648, P := 91770466829, Q := 87358871040, lo := 582422, hi := 1164840, k := 19706521236605, N0 := 131732697707648149282234033487265745795, pe := [(5, 1), (7, 1), (17, 1), (83, 1), (265283624189, 1), (10055139161098872043303, 1)], hprime := hprime_3502, heq := rfl },
  { C := 125067215, D := 65691648, P := 15404401387, Q := 14663880000, lo := 582697, hi := 1165391, k := 3306334252795, N0 := 3711738367825285291267739661064147205, pe := [(5, 1), (7, 1), (23, 1), (6217, 1), (262693, 1), (33770897177, 1), (83600622194413, 1)], hprime := hprime_3503, heq := rfl },
  { C := 125067215, D := 65691648, P := 208545638467, Q := 198520418880, lo := 582815, hi := 1165626, k := 44752290469075, N0 := 680283482310083784867970014044136385325, pe := [(5, 2), (7, 1), (23, 1), (857, 1), (2696521, 1), (73137382381028405194100789, 1)], hprime := hprime_3504, heq := rfl },
  { C := 125067215, D := 65691648, P := 208538819183, Q := 198513927360, lo := 582905, hi := 1165808, k := 44743854993215, N0 := 680238993349153855952204694403426209985, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (37, 1), (1129, 1), (246436373, 1), (64124566657, 1), (67373192111, 1)], hprime := hprime_3505, heq := rfl },
  { C := 125067215, D := 65691648, P := 10897389631, Q := 10373529600, lo := 582918, hi := 1165832, k := 2338082513935, N0 := 1857516420042121408002195596751150065, pe := [(5, 1), (7, 1), (181, 1), (1889, 1), (172987, 1), (897306094153921969244573, 1)], hprime := hprime_3506, heq := rfl },
  { C := 125067215, D := 65691648, P := 208535409541, Q := 198510681600, lo := 582951, hi := 1165899, k := 44739637255285, N0 := 680216749414233254192664342526119928715, pe := [(5, 1), (7, 1), (23, 1), (7856152851889, 1), (107557702447446395767967, 1)], hprime := hprime_3507, heq := rfl },
  { C := 125067215, D := 65691648, P := 24507605803, Q := 23329474560, lo := 582992, hi := 1165981, k := 5257541901115, N0 := 9394841889613159198890890332699174085, pe := [(5, 1), (7, 1), (43, 1), (6242419860208079201920857363919717, 1)], hprime := hprime_3508, heq := rfl },
  { C := 125067215, D := 65691648, P := 34700358569, Q := 33032240640, lo := 583019, hi := 1166035, k := 7443822134105, N0 := 18834566466055986064663619943444528295, pe := [(5, 1), (7, 1), (67, 1), (2281, 1), (3037691, 1), (1159161374756663047599541, 1)], hprime := hprime_3509, heq := rfl },
  { C := 125067215, D := 65691648, P := 137612334851, Q := 130997025600, lo := 583022, hi := 1166040, k := 29520062367635, N0 := 296211851068943867168606087941560416365, pe := [(5, 1), (7, 1), (193, 1), (16651, 1), (37061, 1), (71059086879532236811269193, 1)], hprime := hprime_3510, heq := rfl },
  { C := 125067215, D := 65691648, P := 829889293, Q := 789994800, lo := 583060, hi := 1166116, k := 178013031805, N0 := 10772785832022434154191952755864195, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (3710417899, 1), (7531727933, 1), (10188654551, 1)], hprime := hprime_3511, heq := rfl },
  { C := 125067215, D := 65691648, P := 3402293857, Q := 3238738560, lo := 583228, hi := 1166453, k := 729588495505, N0 := 181063680816761584652856605288893295, pe := [(5, 1), (23, 1), (1511, 1), (2283731, 1), (373121567719, 1), (1222851553127, 1)], hprime := hprime_3512, heq := rfl },
  { C := 125067215, D := 65691648, P := 208497903479, Q := 198474978240, lo := 583451, hi := 1166899, k := 44693242138055, N0 := 679972090134058593564782021369898316345, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (97, 1), (757, 1), (3299, 1), (96223, 1), (415401589, 1), (5131558800001, 1)], hprime := hprime_3513, heq := rfl },
  { C := 125067215, D := 65691648, P := 15651083627, Q := 14898703680, lo := 583502, hi := 1167001, k := 3354644740475, N0 := 3831567901783120662203638877295969925, pe := [(5, 2), (7, 1), (21894673724474975212592222155976971, 1)], hprime := hprime_3514, heq := rfl },
  { C := 125067215, D := 65691648, P := 91753242319, Q := 87342474240, lo := 583619, hi := 1167236, k := 19662388823455, N0 := 131683251745367496272583230390937614945, pe := [(5, 1), (7, 2), (23, 1), (8059, 1), (2899716008487262170696596857073, 1)], hprime := hprime_3515, heq := rfl },
  { C := 125067215, D := 65691648, P := 6810247313, Q := 6482864640, lo := 583773, hi := 1167543, k := 1459026910145, N0 := 725459995992104134499958530625774655, pe := [(5, 1), (7, 1), (23, 1), (73, 1), (439, 1), (29599, 1), (19278974971, 1), (49279833317017, 1)], hprime := hprime_3516, heq := rfl },
  { C := 125067215, D := 65691648, P := 91749797417, Q := 87339194880, lo := 583860, hi := 1167716, k := 19653562340825, N0 := 131673363666695043048403951184828033575, pe := [(5, 2), (7, 1), (3389, 1), (27495757, 1), (615290171, 1), (13123287824348803, 1)], hprime := hprime_3517, heq := rfl },
  { C := 125067215, D := 65691648, P := 8097012961, Q := 7707772800, lo := 583865, hi := 1167726, k := 1734431975185, N0 := 1025504028825778432542555978246936815, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (30347, 1), (1773181, 1), (2463815704328295309847, 1)], hprime := hprime_3518, heq := rfl },
  { C := 125067215, D := 65691648, P := 208463807059, Q := 198442520640, lo := 583907, hi := 1167810, k := 44651064758755, N0 := 679749710794732472787032376332204207645, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (443, 1), (557, 1), (10565201, 1), (165800249, 1), (150275414718347, 1)], hprime := hprime_3519, heq := rfl },
  { C := 125067215, D := 65691648, P := 137581521137, Q := 130967692800, lo := 583970, hi := 1167937, k := 29465511245345, N0 := 296079211474622945196438042893089458655, pe := [(5, 1), (7, 1), (68196221, 1), (124045085168752739957096132473, 1)], hprime := hprime_3520, heq := rfl },
  { C := 125067215, D := 65691648, P := 208453578133, Q := 198432783360, lo := 584044, hi := 1168084, k := 44638411544965, N0 := 679683004085011351632157486080530458235, pe := [(5, 1), (7, 1), (23, 1), (49223, 1), (451183, 1), (3727837, 1), (10198418005510209619, 1)], hprime := hprime_3521, heq := rfl },
  { C := 125067215, D := 65691648, P := 2017234727, Q := 1920262080, lo := 584078, hi := 1168152, k := 431947040375, N0 := 63650317405707793524710172092742025, pe := [(5, 2), (112979, 1), (266369, 1), (84601713332119641333931, 1)], hprime := hprime_3522, heq := rfl },
  { C := 125067215, D := 65691648, P := 14781646073, Q := 14071061760, lo := 584149, hi := 1168295, k := 3164782564265, N0 := 3417694980155851140249467309552462935, pe := [(5, 1), (7, 1), (71, 1), (19603, 1), (36229, 1), (98893, 1), (19582244512578541081, 1)], hprime := hprime_3523, heq := rfl },
  { C := 125067215, D := 65691648, P := 208443349207, Q := 198423046080, lo := 584180, hi := 1168358, k := 44625758331175, N0 := 679616300648556406667336443487149547225, pe := [(5, 2), (7, 1), (23, 1), (168848770347467430227909675400534049, 1)], hprime := hprime_3524, heq := rfl },
  { C := 125067215, D := 65691648, P := 6956961959, Q := 6622526400, lo := 584264, hi := 1168526, k := 1489205940215, N0 := 757054174766019633224661070677323785, pe := [(5, 1), (7, 1), (37, 1), (728837, 1), (802096790300353457514912379, 1)], hprime := hprime_3525, heq := rfl },
  { C := 125067215, D := 65691648, P := 208436529923, Q := 198416554560, lo := 584272, hi := 1168541, k := 44617322855315, N0 := 679571833509400985685263441568391627885, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (507882384721637, 1), (40540815731110759021, 1)], hprime := hprime_3526, heq := rfl },
  { C := 125067215, D := 65691648, P := 137571249899, Q := 130957915200, lo := 584287, hi := 1168571, k := 29447327537915, N0 := 296035004877348011063733944422985934085, pe := [(5, 1), (7, 1), (23, 1), (367745347673724237346253347109299297, 1)], hprime := hprime_3527, heq := rfl },
  { C := 125067215, D := 65691648, P := 32362638199, Q := 30806899200, lo := 584324, hi := 1168645, k := 6926834217415, N0 := 16382325001046144224584162849383894585, pe := [(5, 1), (7, 1), (23, 1), (1543, 1), (13189056569678447023491514754579, 1)], hprime := hprime_3528, heq := rfl },
  { C := 125067215, D := 65691648, P := 208416072071, Q := 198397080000, lo := 584546, hi := 1169089, k := 44592016427735, N0 := 679438440820644525912521362900898772265, pe := [(5, 1), (7, 1), (23, 1), (577, 1), (12967, 1), (112807742979042297655749449347, 1)], hprime := hprime_3529, heq := rfl },
  { C := 125067215, D := 65691648, P := 69239707637, Q := 65911211520, lo := 584665, hi := 1169328, k := 14811276948965, N0 := 74989101801631741441806155176702724635, pe := [(5, 1), (7, 1), (4091, 1), (5851, 1), (89509788266388762570731326321, 1)], hprime := hprime_3530, heq := rfl },
  { C := 125067215, D := 65691648, P := 208381975651, Q := 198364622400, lo := 585004, hi := 1170004, k := 44549839048435, N0 := 679216148768416436869540988751013687565, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (2143, 1), (6337, 1), (3654747040166241506598188839, 1)], hprime := hprime_3531, heq := rfl },
  { C := 125067215, D := 65691648, P := 137543859931, Q := 130931841600, lo := 585134, hi := 1170266, k := 29398837651435, N0 := 295917136753315395251679551911581292565, pe := [(5, 1), (7, 1), (684204749, 1), (12357083677314568439081573891, 1)], hprime := hprime_3532, heq := rfl },
  { C := 125067215, D := 65691648, P := 172665975701, Q := 164365286400, lo := 58517209, hi := 117034415, k := 369034231685, N0 := 466337671370924813534182576429792264315, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (35588909, 1), (346331574111355070455256821, 1)], hprime := hprime_3533, heq := rfl },
  { C := 125067215, D := 65691648, P := 208361517799, Q := 198345147840, lo := 585279, hi := 1170554, k := 44524532620855, N0 := 679082790994499189790706618438644441545, pe := [(5, 1), (7, 1), (23, 1), (843581106825464832038144867625645269, 1)], hprime := hprime_3534, heq := rfl },
  { C := 125067215, D := 65691648, P := 137533588693, Q := 130922064000, lo := 585453, hi := 1170903, k := 29380653944005, N0 := 295872942257565867525342855998131335995, pe := [(5, 1), (7, 1), (13, 1), (650270202763881027528226057138750189, 1)], hprime := hprime_3535, heq := rfl },
  { C := 125067215, D := 65691648, P := 208344469589, Q := 198328919040, lo := 585508, hi := 1171013, k := 44503443931205, N0 := 678971669517881466694620288800898187195, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (53, 1), (229, 1), (6397, 1), (30626903, 1), (53073929, 1), (351746793647, 1)], hprime := hprime_3536, heq := rfl },
  { C := 125067215, D := 65691648, P := 208341059947, Q := 198325673280, lo := 585554, hi := 1171105, k := 44499226193275, N0 := 678949446313646647472087638759446549125, pe := [(5, 3), (7, 1), (23, 1), (43, 1), (173, 1), (12743, 1), (1260029663, 1), (282445421058755263, 1)], hprime := hprime_3537, heq := rfl },
  { C := 125067215, D := 65691648, P := 208334240663, Q := 198319181760, lo := 585646, hi := 1171289, k := 44490790717415, N0 := 678905000996265734423706954562640885785, pe := [(5, 1), (7, 1), (23, 2), (4057, 1), (2797757404777, 1), (3230503603929615971, 1)], hprime := hprime_3538, heq := rfl },
  { C := 125067215, D := 65691648, P := 208330831021, Q := 198315936000, lo := 585692, hi := 1171381, k := 44486572979485, N0 := 678882778883119640597858920407286860515, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (293, 1), (9533, 1), (45427, 1), (2736378349, 1), (186839262188933, 1)], hprime := hprime_3539, heq := rfl },
  { C := 125067215, D := 65691648, P := 6541352339, Q := 6226886400, lo := 5857144, hi := 11714285, k := 139677108515, N0 := 669301990984316510091433448092235485, pe := [(5, 1), (7, 2), (47, 1), (1291460207, 1), (45006697405811145134057, 1)], hprime := hprime_3540, heq := rfl },
  { C := 125067215, D := 65691648, P := 24008602757, Q := 22854424320, lo := 5859080, hi := 11718158, k := 512484846965, N0 := 9016143267155149886914523386196906635, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (19302329, 1), (23874332504489395800718351, 1)], hprime := hprime_3541, heq := rfl },
  { C := 125067215, D := 65691648, P := 43009430459, Q := 40941815040, lo := 5859974, hi := 11719945, k := 917934270155, N0 := 28934395627094018587361612589946280245, pe := [(5, 1), (7, 1), (58229, 1), (14197341838550755802759848475083, 1)], hprime := hprime_3542, heq := rfl },
  { C := 125067215, D := 65691648, P := 175393689301, Q := 166961894400, lo := 5860190, hi := 11720376, k := 3743224575685, N0 := 481188189055305648725110678037392640315, pe := [(5, 1), (7, 1), (23, 1), (9629, 1), (5608501967, 1), (11068557238978030471781, 1)], hprime := hprime_3543, heq := rfl },
  { C := 125067215, D := 65691648, P := 137513046217, Q := 130902508800, lo := 586091, hi := 1172179, k := 29344286529145, N0 := 295784563167314871859697338990311614855, pe := [(5, 1), (7, 1), (673, 1), (66258373, 1), (2317085697187, 1), (81791756005411, 1)], hprime := hprime_3544, heq := rfl },
  { C := 125067215, D := 65691648, P := 52538036443, Q := 50012424000, lo := 586335, hi := 1172666, k := 11206574987755, N0 := 43175300973000870108674442620517492245, pe := [(5, 1), (7, 2), (167, 1), (27050025461, 1), (39010825458205297585723, 1)], hprime := hprime_3545, heq := rfl },
  { C := 125067215, D := 65691648, P := 208283096033, Q := 198270495360, lo := 586336, hi := 1172669, k := 44427524648465, N0 := 678571707487179715919947998245746954735, pe := [(5, 1), (7, 1), (23, 1), (1481, 1), (5009, 1), (36543623, 1), (623394859, 1), (4987914026759, 1)], hprime := hprime_3546, heq := rfl },
  { C := 125067215, D := 65691648, P := 32359066361, Q := 30803498880, lo := 586411, hi := 1172820, k := 6901416253865, N0 := 16378708893116088373509502593659381335, pe := [(5, 1), (7, 1), (23, 1), (109, 1), (163, 1), (331, 1), (117203, 1), (29519089600826181238637, 1)], hprime := hprime_3547, heq := rfl },
  { C := 125067215, D := 65691648, P := 208272867107, Q := 198260758080, lo := 586474, hi := 1172945, k := 44414871434675, N0 := 678505058605161040789357749957246683725, pe := [(5, 2), (7, 1), (23, 1), (4219, 1), (1037831, 1), (38499141117928644869924281, 1)], hprime := hprime_3548, heq := rfl },
  { C := 125067215, D := 65691648, P := 137492503741, Q := 130882953600, lo := 586730, hi := 1173458, k := 29307919114285, N0 := 295696197278727955910088988407932149715, pe := [(5, 1), (7, 1), (23, 1), (79427, 1), (12946160111, 1), (357224079583685414579, 1)], hprime := hprime_3549, heq := rfl },
  { C := 125067215, D := 65691648, P := 44686286753, Q := 42538124160, lo := 586757, hi := 1173510, k := 9524908928465, N0 := 31234620557883268988123790502567858735, pe := [(5, 1), (7, 1), (19, 1), (1451, 1), (76832491, 1), (5254602721, 1), (80179321457119, 1)], hprime := hprime_3550, heq := rfl },
  { C := 125067215, D := 65691648, P := 208242180329, Q := 198231546240, lo := 586889, hi := 1173776, k := 44376911793305, N0 := 678305131598702072537910091041502901095, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (47, 1), (308815795723, 1), (4465689322202397012443, 1)], hprime := hprime_3551, heq := rfl },
  { C := 125067215, D := 65691648, P := 208238770687, Q := 198228300480, lo := 586936, hi := 1173868, k := 44372694055375, N0 := 678282919305354507282223599861027391025, pe := [(5, 2), (7, 1), (23, 1), (6997, 1), (24084249746976015711515178194773, 1)], hprime := hprime_3552, heq := rfl },
  { C := 125067215, D := 65691648, P := 1266619309, Q := 1205730288, lo := 586970, hi := 1173937, k := 269882614813, N0 := 25094578573461038427163323367300067, pe := [(7, 1), (23, 1), (72883675909927, 1), (2138571438875781061, 1)], hprime := hprime_3553, heq := rfl },
  { C := 125067215, D := 65691648, P := 84784205573, Q := 80708328960, lo := 5870041, hi := 11740079, k := 1806414462965, N0 := 112438991726830582799055696977952948235, pe := [(5, 1), (7, 3), (29, 1), (167, 1), (13537496242279359985053200763803, 1)], hprime := hprime_3554, heq := rfl },
  { C := 125067215, D := 65691648, P := 137478808757, Q := 130869916800, lo := 587158, hi := 1174312, k := 29283674171045, N0 := 295637294020594500674815180478257092955, pe := [(5, 1), (7, 1), (17, 1), (2116579, 1), (234751172394361313744359644691, 1)], hprime := hprime_3555, heq := rfl },
  { C := 125067215, D := 65691648, P := 91701568789, Q := 87293283840, lo := 587245, hi := 1174487, k := 19529991584005, N0 := 131534969547709406131174891759755462395, pe := [(5, 1), (7, 1), (19, 1), (1907, 1), (121661, 1), (289573, 1), (2944146678444068090353, 1)], hprime := hprime_3556, heq := rfl },
  { C := 125067215, D := 65691648, P := 208211493551, Q := 198202334400, lo := 587305, hi := 1174607, k := 44338952151935, N0 := 678105234051638689996947061050394664065, pe := [(5, 1), (7, 1), (23, 1), (2347711, 1), (25616879929, 1), (14006523320927912107, 1)], hprime := hprime_3557, heq := rfl },
  { C := 125067215, D := 65691648, P := 175386870017, Q := 166955402880, lo := 5873197, hi := 11746391, k := 3734789099825, N0 := 481150772531493741119025532081408634575, pe := [(5, 2), (7, 1), (23, 1), (211199, 1), (2283408846679, 1), (247879017366677743, 1)], hprime := hprime_3558, heq := rfl },
  { C := 125067215, D := 65691648, P := 208187626057, Q := 198179614080, lo := 587629, hi := 1175255, k := 44309427986425, N0 := 677949778548690044314310867597799251975, pe := [(5, 2), (7, 1), (23, 1), (41984561, 1), (4011825384806016120366236399, 1)], hprime := hprime_3559, heq := rfl },
  { C := 125067215, D := 65691648, P := 28600565447, Q := 27225676800, lo := 587749, hi := 1175495, k := 6085933212695, N0 := 12794901177013362497713165922469731305, pe := [(5, 1), (7, 1), (17, 1), (37389145856355077, 1), (575141129841136247, 1)], hprime := hprime_3560, heq := rfl },
  { C := 125067215, D := 65691648, P := 91691234083, Q := 87283445760, lo := 587976, hi := 1175949, k := 19503512136115, N0 := 131505323132230884502651156751923435085, pe := [(5, 1), (7, 1), (181, 1), (1009, 1), (89371, 1), (230201913815581937414822809, 1)], hprime := hprime_3561, heq := rfl },
  { C := 125067215, D := 65691648, P := 208156939279, Q := 198150402240, lo := 588046, hi := 1176090, k := 44271468345055, N0 := 677749933373885480814209400139376429345, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (70620617, 1), (290775786351576741809780957, 1)], hprime := hprime_3562, heq := rfl },
  { C := 125067215, D := 65691648, P := 69211979173, Q := 65884815360, lo := 588113, hi := 1176224, k := 14718543113365, N0 := 74929051222639646012094701929762345835, pe := [(5, 1), (7, 3), (13, 2), (160483, 1), (2999597, 1), (117697331, 1), (4562898887821, 1)], hprime := hprime_3563, heq := rfl },
  { C := 125067215, D := 65691648, P := 91687789181, Q := 87280166400, lo := 588220, hi := 1176437, k := 19494685653485, N0 := 131495441736260495544977166024750122515, pe := [(5, 1), (7, 1), (167, 1), (11313206415353, 1), (1988568115628069762879, 1)], hprime := hprime_3564, heq := rfl },
  { C := 125067215, D := 65691648, P := 137441147551, Q := 130834065600, lo := 588336, hi := 1176670, k := 29217000577135, N0 := 295475340314541014793730715063284606865, pe := [(5, 1), (7, 1), (178223, 1), (1690325347, 1), (28023291440453849130119, 1)], hprime := hprime_3565, heq := rfl },
  { C := 125067215, D := 65691648, P := 13276743253, Q := 12638502576, lo := 588405, hi := 1176808, k := 2822016620101, N0 := 2757216127139580422921060446218725819, pe := [(7, 1), (17, 1), (23, 1), (631, 1), (3178061, 1), (703624937, 1), (713942444266361, 1)], hprime := hprime_3566, heq := rfl },
  { C := 125067215, D := 65691648, P := 34689685367, Q := 33022080000, lo := 588430, hi := 1176857, k := 7373098737095, N0 := 18822981607787180054204600411451662905, pe := [(5, 1), (7, 1), (13, 1), (317, 1), (488021, 1), (267410987949515379740000063, 1)], hprime := hprime_3567, heq := rfl },
  { C := 125067215, D := 65691648, P := 10890612823, Q := 10367078400, lo := 588449, hi := 1176894, k := 2314666508455, N0 := 1855206824540132638837195187748339545, pe := [(5, 1), (7, 1), (29130853, 1), (1819579717510339235603272279, 1)], hprime := hprime_3568, heq := rfl },
  { C := 125067215, D := 65691648, P := 208126252501, Q := 198121190400, lo := 588464, hi := 1176925, k := 44233508703685, N0 := 677550117658476503024592561605589152315, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (3877, 1), (47491, 1), (157630564671008729464489861, 1)], hprime := hprime_3569, heq := rfl },
  { C := 125067215, D := 65691648, P := 208105794649, Q := 198101715840, lo := 588743, hi := 1177483, k := 44208202276105, N0 := 677416923547868065448450574207861826295, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (8731, 1), (1357493706689686836387249962119, 1)], hprime := hprime_3570, heq := rfl },
  { C := 125067215, D := 65691648, P := 137427452567, Q := 130821028800, lo := 588766, hi := 1177530, k := 29192755633895, N0 := 295416459059181025751852184509343310105, pe := [(5, 1), (7, 1), (41, 1), (109639, 1), (1036667096747, 1), (1811250035367326951, 1)], hprime := hprime_3571, heq := rfl },
  { C := 125067215, D := 65691648, P := 10890048089, Q := 10366540800, lo := 588914, hi := 1177826, k := 2312715174665, N0 := 1855014423101316501464750659912793335, pe := [(5, 1), (7, 1), (1318095083, 1), (40209854943073968586371607, 1)], hprime := hprime_3572, heq := rfl },
  { C := 125067215, D := 65691648, P := 137417181329, Q := 130811251200, lo := 589089, hi := 1178176, k := 29174571926465, N0 := 295372301968146390554287460134640745535, pe := [(5, 1), (7, 1), (89, 1), (103368284253211, 1), (917327491069212688519, 1)], hprime := hprime_3573, heq := rfl },
  { C := 125067215, D := 65691648, P := 208078517513, Q := 198075749760, lo := 589116, hi := 1178228, k := 44174460372665, N0 := 677239351767379689418374087551380830535, pe := [(5, 1), (7, 1), (23, 1), (12539, 1), (2182639, 1), (30739832135520346526258447, 1)], hprime := hprime_3574, heq := rfl },
  { C := 125067215, D := 65691648, P := 208075107871, Q := 198072504000, lo := 589162, hi := 1178322, k := 44170242634735, N0 := 677217156931451730509641450548467125265, pe := [(5, 1), (7, 1), (23, 1), (18061638155963, 1), (46577366998431923084071, 1)], hprime := hprime_3575, heq := rfl },
  { C := 125067215, D := 65691648, P := 175376641091, Q := 166945665600, lo := 5892819, hi := 11785635, k := 3722135886035, N0 := 481094650473497693201609352862676657965, pe := [(5, 1), (7, 1), (23, 1), (2371147, 1), (252043886852336866494213338779, 1)], hprime := hprime_3576, heq := rfl },
  { C := 125067215, D := 65691648, P := 208058059661, Q := 198056275200, lo := 589395, hi := 1178788, k := 44149153945085, N0 := 677106188207255562949401344964386662915, pe := [(5, 1), (7, 1), (23, 1), (841125699636342314222858813620356103, 1)], hprime := hprime_3577, heq := rfl },
  { C := 125067215, D := 65691648, P := 208054650019, Q := 198053029440, lo := 589442, hi := 1178881, k := 44144936207155, N0 := 677083995553505054834037939733668183245, pe := [(5, 1), (7, 1), (23, 1), (31337, 1), (3967507, 1), (6765058379593358035222651, 1)], hprime := hprime_3578, heq := rfl },
  { C := 125067215, D := 65691648, P := 3691721549, Q := 3514252800, lo := 589559, hi := 1179115, k := 783152312765, N0 := 213179563174569990211230851271495235, pe := [(5, 1), (23, 1), (547, 1), (8264542799, 1), (410054486728485701813, 1)], hprime := hprime_3579, heq := rfl },
  { C := 125067215, D := 65691648, P := 208044421093, Q := 198043292160, lo := 589582, hi := 1179161, k := 44132282993365, N0 := 677017419774430981281316955813707969835, pe := [(5, 1), (7, 1), (23, 1), (841015428291218610287350255669202447, 1)], hprime := hprime_3580, heq := rfl },
  { C := 125067215, D := 65691648, P := 137400062599, Q := 130794955200, lo := 589628, hi := 1179254, k := 29144265747415, N0 := 295298714150679820622811345302047724585, pe := [(5, 1), (7, 1), (13, 1), (113, 1), (161141, 1), (2306257717, 1), (15454601977594475767, 1)], hprime := hprime_3581, heq := rfl },
  { C := 125067215, D := 65691648, P := 208037601809, Q := 198036800640, lo := 589675, hi := 1179348, k := 44123847517505, N0 := 676973037740196141240643993010563848895, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (10645067029486534180999197940255741, 1)], hprime := hprime_3582, heq := rfl },
  { C := 125067215, D := 65691648, P := 122404055119, Q := 116519659200, lo := 5896928, hi := 11793854, k := 2596052899615, N0 := 234357384950162479047366931578183772385, pe := [(5, 1), (7, 1), (17, 1), (620992681, 1), (6162942926513, 1), (102916983876211, 1)], hprime := hprime_3583, heq := rfl },
  { C := 125067215, D := 65691648, P := 208034192167, Q := 198033554880, lo := 589722, hi := 1179441, k := 44119629779575, N0 := 676950847268623083918649819552040594825, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (37, 1), (733, 1), (364784714048909291388945398609, 1)], hprime := hprime_3584, heq := rfl },
  { C := 125067215, D := 65691648, P := 69198114941, Q := 65871617280, lo := 589854, hi := 1179704, k := 14672176195565, N0 := 74899034953245838970487564441718511635, pe := [(5, 1), (7, 1), (23, 1), (1747, 1), (20680411, 1), (2575302628046499300170071, 1)], hprime := hprime_3585, heq := rfl },
  { C := 125067215, D := 65691648, P := 208023963241, Q := 198023817600, lo := 589862, hi := 1179722, k := 44106976565785, N0 := 676884278036081362746036530948666058215, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (199, 1), (3795643, 1), (472849547, 1), (44420277279764849, 1)], hprime := hprime_3586, heq := rfl },
  { C := 125067215, D := 65691648, P := 8547829691, Q := 8136905280, lo := 5900553, hi := 11801104, k := 181178522315, N0 := 1142875053037991480042782561444504885, pe := [(5, 1), (7, 1), (1138367, 1), (28684574433326522743111907833, 1)], hprime := hprime_3587, heq := rfl },
  { C := 125067215, D := 65691648, P := 208006915031, Q := 198007588800, lo := 590096, hi := 1180189, k := 44085887876135, N0 := 676773336589103330102911822517025915865, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (89, 1), (347, 1), (6079, 1), (17597, 1), (5414511032269113161011, 1)], hprime := hprime_3588, heq := rfl },
  { C := 125067215, D := 65691648, P := 137379520123, Q := 130775400000, lo := 590277, hi := 1180551, k := 29107898332555, N0 := 295210420871245343111407410059589667445, pe := [(5, 1), (7, 1), (9839, 1), (6701207281, 1), (9153192847, 1), (13976132676599, 1)], hprime := hprime_3589, heq := rfl },
  { C := 125067215, D := 65691648, P := 10888353887, Q := 10364928000, lo := 590317, hi := 1180631, k := 2306861173295, N0 := 1854437278649190790939391389865866705, pe := [(5, 1), (7, 2), (12342389, 1), (613263100813670176865187481, 1)], hprime := hprime_3590, heq := rfl },
  { C := 125067215, D := 65691648, P := 207983047537, Q := 197984868480, lo := 590424, hi := 1180845, k := 44056363710625, N0 := 676618033838576239956121853118096295775, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (157109179, 1), (20188323502857304089195233, 1)], hprime := hprime_3591, heq := rfl },
  { C := 125067215, D := 65691648, P := 28596965401, Q := 27222249600, lo := 590499, hi := 1180995, k := 6056828253385, N0 := 12791680206903793199758796048573090615, pe := [(5, 1), (7, 3), (13, 1), (17, 1), (4436184776831, 1), (7607843465581499311, 1)], hprime := hprime_3592, heq := rfl },
  { C := 125067215, D := 65691648, P := 207976228253, Q := 197978376960, lo := 590518, hi := 1181032, k := 44047928234765, N0 := 676573664897406104675664280948123528435, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (3803005339351935609879791354645027, 1)], hprime := hprime_3593, heq := rfl },
  { C := 125067215, D := 65691648, P := 137358977647, Q := 130755844800, lo := 590927, hi := 1181851, k := 29071530917695, N0 := 295122140793474945316040641242571866305, pe := [(5, 1), (7, 1), (43, 1), (196094445709950129778100093848884961, 1)], hprime := hprime_3594, heq := rfl },
  { C := 125067215, D := 65691648, P := 52517070847, Q := 49992465600, lo := 590935, hi := 1181866, k := 11114902636495, N0 := 43140848587171922537861986924497811505, pe := [(5, 1), (7, 1), (19, 1), (661, 1), (366343, 1), (678796903, 1), (394673374500245413, 1)], hprime := hprime_3595, heq := rfl },
  { C := 125067215, D := 65691648, P := 15395471669, Q := 14655379200, lo := 590967, hi := 1181932, k := 3258172611365, N0 := 3707436239475400189120934001785660635, pe := [(5, 1), (7, 1), (23, 1), (173191, 1), (1783069, 1), (14913663542583886795933, 1)], hprime := hprime_3596, heq := rfl },
  { C := 125067215, D := 65691648, P := 207931902907, Q := 197936182080, lo := 591128, hi := 1182252, k := 43993097641675, N0 := 676285302240183800744940078141472956725, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (572311, 1), (47512693, 1), (126993599, 1), (3742804480229, 1)], hprime := hprime_3597, heq := rfl },
  { C := 125067215, D := 65691648, P := 22917111827, Q := 21815438400, lo := 591133, hi := 1182263, k := 4848630514595, N0 := 8214997975142084947261695262573837405, pe := [(5, 1), (7, 3), (1307, 1), (3664947423780935107109596125181, 1)], hprime := hprime_3598, heq := rfl },
  { C := 125067215, D := 65691648, P := 13273845139, Q := 12635743680, lo := 591168, hi := 1182334, k := 2808213551395, N0 := 2756012518738464406336810543013021405, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (31, 1), (71, 1), (383, 1), (692651, 1), (1342077131, 1), (256995563431, 1)], hprime := hprime_3599, heq := rfl }]
