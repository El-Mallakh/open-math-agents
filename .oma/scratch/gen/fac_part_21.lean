-- fac_part_21.lean (t387): gap-table entries 8400..8799 (400 entries).
-- hprime_8400.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_8400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (87298769, 1), (406722994243, 1), (2863815235681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP87298769
  · exact FacP15.primeP406722994243
  · exact FacP16.primeP2863815235681

private theorem hprime_8401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (23, 1), (53, 1), (195543277, 1), (2274086396365275477961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP10.primeP195543277
  · exact FacP23.primeP2274086396365275477961

private theorem hprime_8402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (97055186573, 1), (17808131774530919328433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP97055186573
  · exact FacP24.primeP17808131774530919328433

private theorem hprime_8403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (31, 1), (53, 1), (101180433422169412976684748439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP101180433422169412976684748439

private theorem hprime_8404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (367, 1), (9001, 1), (2035600724090932038859831, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP367
  · exact FacP0.primeP9001
  · exact FacP25.primeP2035600724090932038859831

private theorem hprime_8405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (31, 1), (13114039, 1), (67130485861, 1), (83381391307, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP8.primeP13114039
  · exact FacP14.primeP67130485861
  · exact FacP14.primeP83381391307

private theorem hprime_8406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22181527, 1), (141396983983, 1), (550860741820049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP22181527
  · exact FacP14.primeP141396983983
  · exact FacP18.primeP550860741820049

private theorem hprime_8407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (41, 1), (53, 1), (733, 1), (198886759938357847911458467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP26.primeP198886759938357847911458467

private theorem hprime_8408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (1847, 1), (22705759323283, 1), (66411676222609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1847
  · exact FacP17.primeP22705759323283
  · exact FacP17.primeP66411676222609

private theorem hprime_8409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (246811, 1), (162665236842085560262505893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP4.primeP246811
  · exact FacP26.primeP162665236842085560262505893

private theorem hprime_8410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (2089, 1), (16747, 1), (5575783, 1), (15024315745371029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP2089
  · exact FacP1.primeP16747
  · exact FacP7.primeP5575783
  · exact FacP19.primeP15024315745371029

private theorem hprime_8411 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (227, 1), (5705547539, 1), (102519524648553500701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP12.primeP5705547539
  · exact FacP23.primeP102519524648553500701

private theorem hprime_8412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (197, 1), (6317, 1), (60302009343751973124168607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP6317
  · exact FacP26.primeP60302009343751973124168607

private theorem hprime_8413 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (50881729, 1), (972851290936669968515611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP9.primeP50881729
  · exact FacP25.primeP972851290936669968515611

private theorem hprime_8414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1613, 1), (1069933669832148498911474709203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1613
  · exact FacP28.primeP1069933669832148498911474709203

private theorem hprime_8415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (58664430401, 1), (39275836691292031361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP14.primeP58664430401
  · exact FacP22.primeP39275836691292031361

private theorem hprime_8416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (743, 1), (12113, 1), (165059, 1), (14284577, 1), (73116761323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP1.primeP12113
  · exact FacP4.primeP165059
  · exact FacP8.primeP14284577
  · exact FacP14.primeP73116761323

private theorem hprime_8417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (41621, 1), (124425045469, 1), (336206604232621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP991
  · exact FacP2.primeP41621
  · exact FacP14.primeP124425045469
  · exact FacP18.primeP336206604232621

private theorem hprime_8418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (257, 1), (397, 1), (107057, 1), (151049, 1), (61498894646895691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP397
  · exact FacP3.primeP107057
  · exact FacP3.primeP151049
  · exact FacP20.primeP61498894646895691

private theorem hprime_8419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (85555117, 1), (617730403, 1), (1717698393780661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP9.primeP85555117
  · exact FacP11.primeP617730403
  · exact FacP19.primeP1717698393780661

private theorem hprime_8420 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1724682132180653499993482425132289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1724682132180653499993482425132289

private theorem hprime_8421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6143, 1), (56487540696761, 1), (4969910536456133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6143
  · exact FacP17.primeP56487540696761
  · exact FacP19.primeP4969910536456133

private theorem hprime_8422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1987, 1), (2459, 1), (8069, 1), (19398193, 1), (25333764912691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP1987
  · exact FacP0.primeP2459
  · exact FacP0.primeP8069
  · exact FacP8.primeP19398193
  · exact FacP17.primeP25333764912691

private theorem hprime_8423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1724284489063980490683465770763859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1724284489063980490683465770763859

private theorem hprime_8424 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5730521, 1), (300850737186779076542257429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5730521
  · exact FacP27.primeP300850737186779076542257429

private theorem hprime_8425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (13350823, 1), (929100765059, 1), (2622232207079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP13350823
  · exact FacP15.primeP929100765059
  · exact FacP16.primeP2622232207079

private theorem hprime_8426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (419, 1), (1277, 1), (34303631, 1), (716940895431622513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP419
  · exact FacP0.primeP1277
  · exact FacP9.primeP34303631
  · exact FacP21.primeP716940895431622513

private theorem hprime_8427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131, 1), (34159, 1), (13281938925617453921810429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP2.primeP34159
  · exact FacP26.primeP13281938925617453921810429

private theorem hprime_8428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (61, 1), (1343893, 1), (47491921, 1), (2749593307847143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP6.primeP1343893
  · exact FacP9.primeP47491921
  · exact FacP19.primeP2749593307847143

private theorem hprime_8429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (479, 1), (1223, 1), (292807, 1), (688058443195014873187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP1223
  · exact FacP4.primeP292807
  · exact FacP23.primeP688058443195014873187

private theorem hprime_8430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (599, 1), (5165452484289319347979910473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP0.primeP599
  · exact FacP27.primeP5165452484289319347979910473

private theorem hprime_8431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (2459, 1), (31091, 1), (188595343841, 1), (9193810115417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2459
  · exact FacP2.primeP31091
  · exact FacP14.primeP188595343841
  · exact FacP16.primeP9193810115417

private theorem hprime_8432 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (359, 1), (619, 1), (953, 1), (105449, 1), (108190501364534989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP619
  · exact FacP0.primeP953
  · exact FacP3.primeP105449
  · exact FacP20.primeP108190501364534989

private theorem hprime_8433 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2081, 1), (6356747, 1), (4490211477473250752813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2081
  · exact FacP7.primeP6356747
  · exact FacP24.primeP4490211477473250752813

private theorem hprime_8434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (97327, 1), (57648893914586025041453501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP3.primeP97327
  · exact FacP26.primeP57648893914586025041453501

private theorem hprime_8435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (152093, 1), (72128726796261769401479039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP3.primeP152093
  · exact FacP26.primeP72128726796261769401479039

private theorem hprime_8436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2591, 1), (169373, 1), (16467959, 1), (7320219958860593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2591
  · exact FacP4.primeP169373
  · exact FacP8.primeP16467959
  · exact FacP19.primeP7320219958860593

private theorem hprime_8437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1013, 1), (7321, 1), (232167079702193101655153093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1013
  · exact FacP0.primeP7321
  · exact FacP26.primeP232167079702193101655153093

private theorem hprime_8438 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (331, 1), (887, 1), (35115858882997416356588741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP331
  · exact FacP0.primeP887
  · exact FacP26.primeP35115858882997416356588741

private theorem hprime_8439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1277, 1), (43961, 1), (45001792559, 1), (681455576232383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1277
  · exact FacP2.primeP43961
  · exact FacP14.primeP45001792559
  · exact FacP18.primeP681455576232383

private theorem hprime_8440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (452390353, 1), (3288839516992763358409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP11.primeP452390353
  · exact FacP24.primeP3288839516992763358409

private theorem hprime_8441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5717, 1), (60081851374703, 1), (294770077158017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP5717
  · exact FacP17.primeP60081851374703
  · exact FacP18.primeP294770077158017

private theorem hprime_8442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (557, 1), (90991367, 1), (381567244852168784399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP557
  · exact FacP9.primeP90991367
  · exact FacP23.primeP381567244852168784399

private theorem hprime_8443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (1499333496890617, 1), (5946614603628689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP19.primeP1499333496890617
  · exact FacP19.primeP5946614603628689

private theorem hprime_8444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (172351, 1), (9983531598171428024960170709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP172351
  · exact FacP27.primeP9983531598171428024960170709

private theorem hprime_8445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17939, 1), (707348937499, 1), (135579227280937499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP17939
  · exact FacP15.primeP707348937499
  · exact FacP20.primeP135579227280937499

private theorem hprime_8446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1462477, 1), (178694757193, 1), (6582453118059719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1462477
  · exact FacP14.primeP178694757193
  · exact FacP19.primeP6582453118059719

private theorem hprime_8447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (383, 1), (723754949, 1), (269806397575126607579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP11.primeP723754949
  · exact FacP23.primeP269806397575126607579

private theorem hprime_8448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (491, 1), (23899, 1), (3409036156828343913897607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP1.primeP23899
  · exact FacP25.primeP3409036156828343913897607

private theorem hprime_8449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13020767, 1), (132101115810011590019034527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP13020767
  · exact FacP26.primeP132101115810011590019034527

private theorem hprime_8450 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (34372003, 1), (162000541723, 1), (7912273725287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP9.primeP34372003
  · exact FacP14.primeP162000541723
  · exact FacP16.primeP7912273725287

private theorem hprime_8451 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (5965139, 1), (93500130334167259168507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3083
  · exact FacP7.primeP5965139
  · exact FacP24.primeP93500130334167259168507

private theorem hprime_8452 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (3487643118655712041769900572513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP3487643118655712041769900572513

private theorem hprime_8453 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (89, 1), (479, 1), (47591, 1), (81553, 1), (69706560126090241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP479
  · exact FacP2.primeP47591
  · exact FacP3.primeP81553
  · exact FacP20.primeP69706560126090241

private theorem hprime_8454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (574593119, 1), (8476320341531284788827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP11.primeP574593119
  · exact FacP24.primeP8476320341531284788827

private theorem hprime_8455 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (15213764546886619489395281330743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP29.primeP15213764546886619489395281330743

private theorem hprime_8456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (197, 1), (257, 1), (479, 1), (12310657, 1), (74458819, 1), (590253613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP197
  · exact FacP0.primeP257
  · exact FacP0.primeP479
  · exact FacP8.primeP12310657
  · exact FacP9.primeP74458819
  · exact FacP11.primeP590253613

private theorem hprime_8457 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (107, 1), (1097, 1), (289717, 1), (2706167, 1), (25122442809899131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP107
  · exact FacP0.primeP1097
  · exact FacP4.primeP289717
  · exact FacP6.primeP2706167
  · exact FacP20.primeP25122442809899131

private theorem hprime_8458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (42347407, 1), (455891195727487296702293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP9.primeP42347407
  · exact FacP25.primeP455891195727487296702293

private theorem hprime_8459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (37929383, 1), (45270936268219030570914283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP37929383
  · exact FacP26.primeP45270936268219030570914283

private theorem hprime_8460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1036342508828821, 1), (8674235405480269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP18.primeP1036342508828821
  · exact FacP19.primeP8674235405480269

private theorem hprime_8461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5521, 1), (653659, 1), (5447339, 1), (11568499, 1), (6744150571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5521
  · exact FacP5.primeP653659
  · exact FacP7.primeP5447339
  · exact FacP8.primeP11568499
  · exact FacP12.primeP6744150571

private theorem hprime_8462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (18757147, 1), (53189809, 1), (11548661673216757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP8.primeP18757147
  · exact FacP9.primeP53189809
  · exact FacP19.primeP11548661673216757

private theorem hprime_8463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (65033, 1), (25143840877, 1), (1049855391196136099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP65033
  · exact FacP13.primeP25143840877
  · exact FacP21.primeP1049855391196136099

private theorem hprime_8464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1553, 1), (239711, 1), (4610556488969480596155883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1553
  · exact FacP4.primeP239711
  · exact FacP26.primeP4610556488969480596155883

private theorem hprime_8465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (449, 1), (10111, 1), (8876383, 1), (2505406706628555371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP1.primeP10111
  · exact FacP8.primeP8876383
  · exact FacP21.primeP2505406706628555371

private theorem hprime_8466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2711, 1), (103888933823489, 1), (40536950246948119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2711
  · exact FacP17.primeP103888933823489
  · exact FacP20.primeP40536950246948119

private theorem hprime_8467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (677, 1), (3929, 1), (743777, 1), (1283441, 1), (96554078239627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP0.primeP3929
  · exact FacP5.primeP743777
  · exact FacP6.primeP1283441
  · exact FacP17.primeP96554078239627

private theorem hprime_8468 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89, 1), (22882921, 1), (32742290397373100582707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP8.primeP22882921
  · exact FacP24.primeP32742290397373100582707

private theorem hprime_8469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (8389, 1), (256629962245001490191011583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP797
  · exact FacP0.primeP8389
  · exact FacP26.primeP256629962245001490191011583

private theorem hprime_8470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (52021, 1), (108247, 1), (706508629, 1), (385493154608693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP52021
  · exact FacP3.primeP108247
  · exact FacP11.primeP706508629
  · exact FacP18.primeP385493154608693

private theorem hprime_8471 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7523, 1), (7864123194017086572349370417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP7523
  · exact FacP27.primeP7864123194017086572349370417

private theorem hprime_8472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5325786838067, 1), (322114259581341241367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP5325786838067
  · exact FacP23.primeP322114259581341241367

private theorem hprime_8473 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (28111, 1), (9168067535059, 1), (6655843789300241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP28111
  · exact FacP16.primeP9168067535059
  · exact FacP19.primeP6655843789300241

private theorem hprime_8474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (245021621539210607630850182657927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP245021621539210607630850182657927

private theorem hprime_8475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (7304762855639, 1), (2077780314851210587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP16.primeP7304762855639
  · exact FacP21.primeP2077780314851210587

private theorem hprime_8476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (5385077, 1), (793273657408584383764813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP7.primeP5385077
  · exact FacP25.primeP793273657408584383764813

private theorem hprime_8477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (311, 1), (5737682489226957840300412129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP27.primeP5737682489226957840300412129

private theorem hprime_8478 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (388387497718699, 1), (4414690565482153361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP388387497718699
  · exact FacP22.primeP4414690565482153361

private theorem hprime_8479 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10711, 1), (3759934933, 1), (42570574363522590403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10711
  · exact FacP12.primeP3759934933
  · exact FacP22.primeP42570574363522590403

private theorem hprime_8480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (26293, 1), (65196597635309228828775723673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP26293
  · exact FacP28.primeP65196597635309228828775723673

private theorem hprime_8481 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1381, 1), (1167317, 1), (1063298474754562226406167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1381
  · exact FacP6.primeP1167317
  · exact FacP25.primeP1063298474754562226406167

private theorem hprime_8482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (57698916012403, 1), (2284348143783887581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP57698916012403
  · exact FacP21.primeP2284348143783887581

private theorem hprime_8483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (353, 1), (140131052309298330546279373873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP353
  · exact FacP28.primeP140131052309298330546279373873

private theorem hprime_8484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (938921, 1), (12289787221, 1), (11419255545937633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP938921
  · exact FacP13.primeP12289787221
  · exact FacP19.primeP11419255545937633

private theorem hprime_8485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (947, 1), (380533, 1), (1915492351, 1), (1952026909309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP4.primeP380533
  · exact FacP12.primeP1915492351
  · exact FacP16.primeP1952026909309

private theorem hprime_8486 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (2243, 1), (2531, 1), (1002100660247673404455123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP2243
  · exact FacP0.primeP2531
  · exact FacP25.primeP1002100660247673404455123

private theorem hprime_8487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1517033601293768525897728617828209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1517033601293768525897728617828209

private theorem hprime_8488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (7746843116812674269027845662809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP7746843116812674269027845662809

private theorem hprime_8489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14827, 1), (27933703997, 1), (4133316599385832531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14827
  · exact FacP13.primeP27933703997
  · exact FacP21.primeP4133316599385832531

private theorem hprime_8490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191226103, 1), (25479038989, 1), (2371645025855537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP191226103
  · exact FacP13.primeP25479038989
  · exact FacP19.primeP2371645025855537

private theorem hprime_8491 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2225061326240483, 1), (24812307426647833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP19.primeP2225061326240483
  · exact FacP20.primeP24812307426647833

private theorem hprime_8492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 2), (149, 1), (3086786677740809926353188021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP149
  · exact FacP27.primeP3086786677740809926353188021

private theorem hprime_8493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (359, 1), (431, 1), (19031263167990018053167991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP359
  · exact FacP0.primeP431
  · exact FacP26.primeP19031263167990018053167991

private theorem hprime_8494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (343199422720307, 1), (383416433417683529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP343199422720307
  · exact FacP21.primeP383416433417683529

private theorem hprime_8495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (28037505904571615174788051672199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP29.primeP28037505904571615174788051672199

private theorem hprime_8496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (2399, 1), (8443, 1), (215946980114110950212957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP2399
  · exact FacP0.primeP8443
  · exact FacP25.primeP215946980114110950212957

private theorem hprime_8497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (229, 1), (8293, 1), (78191, 1), (356034129702026240173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP8293
  · exact FacP3.primeP78191
  · exact FacP23.primeP356034129702026240173

private theorem hprime_8498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (631, 1), (26615722681, 1), (777096360001248149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP631
  · exact FacP13.primeP26615722681
  · exact FacP21.primeP777096360001248149

private theorem hprime_8499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (677, 1), (36293, 1), (4777280357, 1), (29905839029611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP0.primeP677
  · exact FacP2.primeP36293
  · exact FacP12.primeP4777280357
  · exact FacP17.primeP29905839029611

private theorem hprime_8500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 2), (53, 1), (131, 1), (468227703974269425414925181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP27.primeP468227703974269425414925181

private theorem hprime_8501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14223565588081, 1), (120174929423003750189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP14223565588081
  · exact FacP23.primeP120174929423003750189

private theorem hprime_8502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (2219731, 1), (720275397687838951311181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP6.primeP2219731
  · exact FacP25.primeP720275397687838951311181

private theorem hprime_8503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (2713, 1), (1397483, 1), (291005672044833945659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1549
  · exact FacP0.primeP2713
  · exact FacP6.primeP1397483
  · exact FacP23.primeP291005672044833945659

private theorem hprime_8504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (4180153, 1), (785336025965699875320659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP7.primeP4180153
  · exact FacP25.primeP785336025965699875320659

private theorem hprime_8505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1361, 1), (13184447, 1), (63015222251, 1), (1511223893117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1361
  · exact FacP8.primeP13184447
  · exact FacP14.primeP63015222251
  · exact FacP15.primeP1511223893117

private theorem hprime_8506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (113, 1), (1163224086145737505811960443411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP28.primeP1163224086145737505811960443411

private theorem hprime_8507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (50745379, 1), (33667151024378964180783791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP50745379
  · exact FacP26.primeP33667151024378964180783791

private theorem hprime_8508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (109, 1), (4967, 1), (6055703, 1), (12707514408946079561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP4967
  · exact FacP7.primeP6055703
  · exact FacP22.primeP12707514408946079561

private theorem hprime_8509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (659, 1), (1493, 1), (4519, 1), (236616599, 1), (7151813468581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP659
  · exact FacP0.primeP1493
  · exact FacP0.primeP4519
  · exact FacP10.primeP236616599
  · exact FacP16.primeP7151813468581

private theorem hprime_8510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (16553, 1), (5429757754239124548849626737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP1.primeP16553
  · exact FacP27.primeP5429757754239124548849626737

private theorem hprime_8511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1787, 1), (4679, 1), (144460391, 1), (201956995240470289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1787
  · exact FacP0.primeP4679
  · exact FacP10.primeP144460391
  · exact FacP20.primeP201956995240470289

private theorem hprime_8512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149730937, 1), (412643207917, 1), (27636229024021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP149730937
  · exact FacP15.primeP412643207917
  · exact FacP17.primeP27636229024021

private theorem hprime_8513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (136213421, 1), (274487264485069731756149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP10.primeP136213421
  · exact FacP25.primeP274487264485069731756149

private theorem hprime_8514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (109, 1), (17732105362267, 1), (28492738137997423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP17.primeP17732105362267
  · exact FacP20.primeP28492738137997423

private theorem hprime_8515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (226762871, 1), (1024964359, 1), (12641493579901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP10.primeP226762871
  · exact FacP11.primeP1024964359
  · exact FacP16.primeP12641493579901

private theorem hprime_8516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (27481, 1), (77747, 1), (798968963774992580367877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP27481
  · exact FacP3.primeP77747
  · exact FacP25.primeP798968963774992580367877

private theorem hprime_8517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (67, 1), (353, 1), (1301, 1), (28388694289, 1), (6760018791829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP353
  · exact FacP0.primeP1301
  · exact FacP13.primeP28388694289
  · exact FacP16.primeP6760018791829

private theorem hprime_8518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (131264461464699518074497955220593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP131264461464699518074497955220593

private theorem hprime_8519 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12022511, 1), (141909986751163351977751949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP12022511
  · exact FacP26.primeP141909986751163351977751949

private theorem hprime_8520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1532840575514889418540624072941659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1532840575514889418540624072941659

private theorem hprime_8521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (31, 1), (53, 1), (341830979880809695134778552999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP28.primeP341830979880809695134778552999

private theorem hprime_8522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1705539123942944915398346013203459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1705539123942944915398346013203459

private theorem hprime_8523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (15797, 1), (687609143451823743929071121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP1.primeP15797
  · exact FacP27.primeP687609143451823743929071121

private theorem hprime_8524 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1091, 1), (200703471664678593967568533547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1091
  · exact FacP28.primeP200703471664678593967568533547

private theorem hprime_8525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (7523, 1), (24439, 1), (104204704887397782248423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP7523
  · exact FacP1.primeP24439
  · exact FacP24.primeP104204704887397782248423

private theorem hprime_8526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1397437, 1), (5332256790209, 1), (228803548452173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1397437
  · exact FacP16.primeP5332256790209
  · exact FacP18.primeP228803548452173

private theorem hprime_8527 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (601, 1), (5807, 1), (38501, 1), (11406954548730253794287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP0.primeP5807
  · exact FacP2.primeP38501
  · exact FacP24.primeP11406954548730253794287

private theorem hprime_8528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (18731523129861297203378901860399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP18731523129861297203378901860399

private theorem hprime_8529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (239362301, 1), (7120390154549218644367789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP239362301
  · exact FacP26.primeP7120390154549218644367789

private theorem hprime_8530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89699005086290464743082390444711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP29.primeP89699005086290464743082390444711

private theorem hprime_8531 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8167, 1), (654619621309, 1), (318758797197940213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8167
  · exact FacP15.primeP654619621309
  · exact FacP21.primeP318758797197940213

private theorem hprime_8532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (339243309260953, 1), (717485019940703309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP339243309260953
  · exact FacP21.primeP717485019940703309

private theorem hprime_8533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (311, 1), (165710689, 1), (2542858001135633178707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP10.primeP165710689
  · exact FacP23.primeP2542858001135633178707

private theorem hprime_8534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6679, 1), (1495063, 1), (10035057755694693805801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP6679
  · exact FacP6.primeP1495063
  · exact FacP24.primeP10035057755694693805801

private theorem hprime_8535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (18233, 1), (5851330460683, 1), (325825519659869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18233
  · exact FacP16.primeP5851330460683
  · exact FacP18.primeP325825519659869

private theorem hprime_8536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (241, 1), (349, 1), (270343, 1), (9520801921276139140901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP349
  · exact FacP4.primeP270343
  · exact FacP24.primeP9520801921276139140901

private theorem hprime_8537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (481801, 1), (1981621, 1), (928471006433982379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP5.primeP481801
  · exact FacP6.primeP1981621
  · exact FacP21.primeP928471006433982379

private theorem hprime_8538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13862695303, 1), (122836424105465271281603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP13862695303
  · exact FacP25.primeP122836424105465271281603

private theorem hprime_8539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (213878548902511, 1), (346147703568681353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP18.primeP213878548902511
  · exact FacP21.primeP346147703568681353

private theorem hprime_8540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1702520638169327544478932218474939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1702520638169327544478932218474939

private theorem hprime_8541 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1991765887, 1), (854725395018809617519907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP1991765887
  · exact FacP25.primeP854725395018809617519907

private theorem hprime_8542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (1847, 1), (8353, 1), (263923111, 1), (1692525930042797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP1847
  · exact FacP0.primeP8353
  · exact FacP10.primeP263923111
  · exact FacP19.primeP1692525930042797

private theorem hprime_8543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (191, 1), (4547, 1), (18047, 1), (351157, 1), (505277, 1), (578948497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP191
  · exact FacP0.primeP4547
  · exact FacP1.primeP18047
  · exact FacP4.primeP351157
  · exact FacP5.primeP505277
  · exact FacP11.primeP578948497

private theorem hprime_8544 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (503, 1), (1861, 1), (388159, 1), (69466231, 1), (296982267031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP503
  · exact FacP0.primeP1861
  · exact FacP4.primeP388159
  · exact FacP9.primeP69466231
  · exact FacP15.primeP296982267031

private theorem hprime_8545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11519, 1), (24097, 1), (6129060184288128104328323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11519
  · exact FacP1.primeP24097
  · exact FacP26.primeP6129060184288128104328323

private theorem hprime_8546 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (215239, 1), (8745119, 1), (903769029665945861399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP215239
  · exact FacP8.primeP8745119
  · exact FacP23.primeP903769029665945861399

private theorem hprime_8547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (36919, 1), (7958063, 1), (48653308915712708863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP2.primeP36919
  · exact FacP7.primeP7958063
  · exact FacP22.primeP48653308915712708863

private theorem hprime_8548 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2173228017531887, 1), (782662784679938647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP2173228017531887
  · exact FacP21.primeP782662784679938647

private theorem hprime_8549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1831, 1), (771073374871, 1), (41535992522517821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1831
  · exact FacP15.primeP771073374871
  · exact FacP20.primeP41535992522517821

private theorem hprime_8550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1279, 1), (2065489, 1), (123091177091, 1), (5229704122459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1279
  · exact FacP6.primeP2065489
  · exact FacP14.primeP123091177091
  · exact FacP16.primeP5229704122459

private theorem hprime_8551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (619, 1), (119677, 1), (6870125147072275913233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP619
  · exact FacP3.primeP119677
  · exact FacP24.primeP6870125147072275913233

private theorem hprime_8552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (12979072735015086200240504167639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP29.primeP12979072735015086200240504167639

private theorem hprime_8553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (36277, 1), (36312621151, 1), (1290620301429401717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP36277
  · exact FacP13.primeP36312621151
  · exact FacP21.primeP1290620301429401717

private theorem hprime_8554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3779, 1), (10301, 1), (271607257, 1), (160794603665778253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3779
  · exact FacP1.primeP10301
  · exact FacP10.primeP271607257
  · exact FacP20.primeP160794603665778253

private theorem hprime_8555 : ∀ q e, (q, e) ∈ [(5, 3), (13, 1), (23, 1), (911, 1), (1944812502103, 1), (15186752827789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP911
  · exact FacP16.primeP1944812502103
  · exact FacP17.primeP15186752827789

private theorem hprime_8556 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (304354997, 1), (325789367, 1), (17141220479501161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP304354997
  · exact FacP10.primeP325789367
  · exact FacP20.primeP17141220479501161

private theorem hprime_8557 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1699612487388183619288729021075409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1699612487388183619288729021075409

private theorem hprime_8558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (383926063, 1), (632391373694517724606549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP383926063
  · exact FacP25.primeP632391373694517724606549

private theorem hprime_8559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61, 1), (67, 1), (3271, 1), (49261, 1), (201985171, 1), (311590924367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP67
  · exact FacP0.primeP3271
  · exact FacP2.primeP49261
  · exact FacP10.primeP201985171
  · exact FacP15.primeP311590924367

private theorem hprime_8560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (71437, 1), (437818249009, 1), (54324442863844823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP71437
  · exact FacP15.primeP437818249009
  · exact FacP20.primeP54324442863844823

private theorem hprime_8561 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (130689736096122399017553880883153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP130689736096122399017553880883153

private theorem hprime_8562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (2268073657317187276975138296311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP28.primeP2268073657317187276975138296311

private theorem hprime_8563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3271, 1), (4801, 1), (215273, 1), (502490651566300961983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3271
  · exact FacP0.primeP4801
  · exact FacP4.primeP215273
  · exact FacP23.primeP502490651566300961983

private theorem hprime_8564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5303, 1), (334699, 1), (4714142243730142583099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP5303
  · exact FacP4.primeP334699
  · exact FacP24.primeP4714142243730142583099

private theorem hprime_8565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (1826239, 1), (12639817, 1), (1206071735908628623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP6.primeP1826239
  · exact FacP8.primeP12639817
  · exact FacP21.primeP1206071735908628623

private theorem hprime_8566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (691, 1), (334699, 1), (3535051288221227341313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP691
  · exact FacP4.primeP334699
  · exact FacP24.primeP3535051288221227341313

private theorem hprime_8567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 3), (53, 1), (205051780353524140581464818369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP28.primeP205051780353524140581464818369

private theorem hprime_8568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (349, 1), (1019, 1), (1579, 1), (177871551038090423003123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP1019
  · exact FacP0.primeP1579
  · exact FacP25.primeP177871551038090423003123

private theorem hprime_8569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (4507, 1), (10613233, 1), (6020868709, 1), (256312053677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP4507
  · exact FacP8.primeP10613233
  · exact FacP12.primeP6020868709
  · exact FacP15.primeP256312053677

private theorem hprime_8570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5437511, 1), (1548076278919, 1), (201641301277771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5437511
  · exact FacP15.primeP1548076278919
  · exact FacP18.primeP201641301277771

private theorem hprime_8571 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2551, 1), (44279, 1), (2146581293398035735810353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2551
  · exact FacP2.primeP44279
  · exact FacP25.primeP2146581293398035735810353

private theorem hprime_8572 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (130510393010530519689217409307103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP130510393010530519689217409307103

private theorem hprime_8573 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (151, 1), (191, 1), (467, 1), (3071942961274328523888367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP191
  · exact FacP0.primeP467
  · exact FacP25.primeP3071942961274328523888367

private theorem hprime_8574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (1051, 1), (2617, 1), (647152304482600358876459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP953
  · exact FacP0.primeP1051
  · exact FacP0.primeP2617
  · exact FacP25.primeP647152304482600358876459

private theorem hprime_8575 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (89269, 1), (1490011, 1), (260261805158666401529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP89269
  · exact FacP6.primeP1490011
  · exact FacP23.primeP260261805158666401529

private theorem hprime_8576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (127979, 1), (7008278368446310629772051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP3.primeP127979
  · exact FacP26.primeP7008278368446310629772051

private theorem hprime_8577 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (10091, 1), (281354077, 1), (664428991144272373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP10091
  · exact FacP10.primeP281354077
  · exact FacP21.primeP664428991144272373

private theorem hprime_8578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (28195663, 1), (38061372631, 1), (1515015503321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP8.primeP28195663
  · exact FacP13.primeP38061372631
  · exact FacP15.primeP1515015503321

private theorem hprime_8579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (149, 1), (21508792425137448124675996559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP27.primeP21508792425137448124675996559

private theorem hprime_8580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (13999, 1), (1900621, 1), (57576292227710675125391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP13999
  · exact FacP6.primeP1900621
  · exact FacP24.primeP57576292227710675125391

private theorem hprime_8581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5351, 1), (785722669859, 1), (403179685481084851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5351
  · exact FacP15.primeP785722669859
  · exact FacP21.primeP403179685481084851

private theorem hprime_8582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (337729435621, 1), (5018238719117552785009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP337729435621
  · exact FacP24.primeP5018238719117552785009

private theorem hprime_8583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (61231, 1), (83606151404235840895755199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP2.primeP61231
  · exact FacP26.primeP83606151404235840895755199

private theorem hprime_8584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (19237, 1), (31153, 1), (2827425522880390855387949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19237
  · exact FacP2.primeP31153
  · exact FacP25.primeP2827425522880390855387949

private theorem hprime_8585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (4614325949, 1), (52453704183523683834173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4614325949
  · exact FacP24.primeP52453704183523683834173

private theorem hprime_8586 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4489031, 1), (1244157203, 1), (15964153620789277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP7.primeP4489031
  · exact FacP11.primeP1244157203
  · exact FacP20.primeP15964153620789277

private theorem hprime_8587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (26465261, 1), (770721521742709653576193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP8.primeP26465261
  · exact FacP25.primeP770721521742709653576193

private theorem hprime_8588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3517, 1), (64231, 1), (86598929647, 1), (3762415744547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP3517
  · exact FacP2.primeP64231
  · exact FacP14.primeP86598929647
  · exact FacP16.primeP3762415744547

private theorem hprime_8589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (113, 1), (439, 1), (7723, 1), (139187, 1), (843901, 1), (1213278849427, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP439
  · exact FacP0.primeP7723
  · exact FacP3.primeP139187
  · exact FacP5.primeP843901
  · exact FacP15.primeP1213278849427

private theorem hprime_8590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (109, 1), (556859, 1), (3277559, 1), (71492928135934939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP5.primeP556859
  · exact FacP7.primeP3277559
  · exact FacP20.primeP71492928135934939

private theorem hprime_8591 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (2209049, 1), (1839129264875229721439533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP6.primeP2209049
  · exact FacP25.primeP1839129264875229721439533

private theorem hprime_8592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (25255525709812210757650532863117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP29.primeP25255525709812210757650532863117

private theorem hprime_8593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (1974427554473432140710773544037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP28.primeP1974427554473432140710773544037

private theorem hprime_8594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (41, 2), (53, 1), (31307, 1), (190238573880354124513093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP2.primeP31307
  · exact FacP25.primeP190238573880354124513093

private theorem hprime_8595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (241, 1), (540181, 1), (54018761, 1), (34366895301955417, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP5.primeP540181
  · exact FacP9.primeP54018761
  · exact FacP20.primeP34366895301955417

private theorem hprime_8596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (32681584633811, 1), (51756233632907159969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP32681584633811
  · exact FacP22.primeP51756233632907159969

private theorem hprime_8597 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (1123, 1), (3559, 1), (17443, 1), (495018303997315586591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP0.primeP3559
  · exact FacP1.primeP17443
  · exact FacP23.primeP495018303997315586591

private theorem hprime_8598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (43, 1), (53, 1), (197, 1), (259395545787708357926414657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP27.primeP259395545787708357926414657

private theorem hprime_8599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (444901, 1), (55072453, 1), (69012867502677203653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP444901
  · exact FacP9.primeP55072453
  · exact FacP22.primeP69012867502677203653

private theorem hprime_8600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (719, 1), (53189826331, 1), (391234194126471277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP719
  · exact FacP14.primeP53189826331
  · exact FacP21.primeP391234194126471277

private theorem hprime_8601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (167, 1), (2447, 1), (8392013183498438227047227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP2447
  · exact FacP26.primeP8392013183498438227047227

private theorem hprime_8602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (599743511687, 1), (3554652803822125399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP15.primeP599743511687
  · exact FacP21.primeP3554652803822125399

private theorem hprime_8603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1690473429518466075157607302908059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1690473429518466075157607302908059

private theorem hprime_8604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (1505064214220139452026773420793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1123
  · exact FacP28.primeP1505064214220139452026773420793

private theorem hprime_8605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (111409, 1), (17575664411204168230259017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP3.primeP111409
  · exact FacP26.primeP17575664411204168230259017

private theorem hprime_8606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (25943, 1), (186282507136489, 1), (316890137350607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP25943
  · exact FacP18.primeP186282507136489
  · exact FacP18.primeP316890137350607

private theorem hprime_8607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 2), (213285651552744805011375764809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP28.primeP213285651552744805011375764809

private theorem hprime_8608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (127289339, 1), (12030932795837334842464501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP127289339
  · exact FacP26.primeP12030932795837334842464501

private theorem hprime_8609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12473, 1), (1021807, 1), (212969727907, 1), (622381087967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP12473
  · exact FacP6.primeP1021807
  · exact FacP14.primeP212969727907
  · exact FacP15.primeP622381087967

private theorem hprime_8610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (186216721903, 1), (477455150991865176677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP14.primeP186216721903
  · exact FacP23.primeP477455150991865176677

private theorem hprime_8611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (83, 1), (30139, 1), (10984913, 1), (46116120216213433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP2.primeP30139
  · exact FacP8.primeP10984913
  · exact FacP20.primeP46116120216213433

private theorem hprime_8612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (332081, 1), (5086019784516471261853369639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP332081
  · exact FacP27.primeP5086019784516471261853369639

private theorem hprime_8613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15349, 1), (13740149, 1), (8007640149014397424109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15349
  · exact FacP8.primeP13740149
  · exact FacP24.primeP8007640149014397424109

private theorem hprime_8614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (10489167028303701190183039310299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP10489167028303701190183039310299

private theorem hprime_8615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (48781, 1), (21608964173449, 1), (1602004859568811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP48781
  · exact FacP17.primeP21608964173449
  · exact FacP19.primeP1602004859568811

private theorem hprime_8616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1249, 1), (34377150478003, 1), (35663998747274147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1249
  · exact FacP17.primeP34377150478003
  · exact FacP20.primeP35663998747274147

private theorem hprime_8617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1688219339969197227217080209397989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1688219339969197227217080209397989

private theorem hprime_8618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7691, 1), (689544652733, 1), (318300747106576813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP7691
  · exact FacP15.primeP689544652733
  · exact FacP21.primeP318300747106576813

private theorem hprime_8619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (3465761648842062345694779464497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP29.primeP3465761648842062345694779464497

private theorem hprime_8620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1663, 1), (9209, 1), (19531, 1), (5642131912054248604967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1663
  · exact FacP0.primeP9209
  · exact FacP1.primeP19531
  · exact FacP24.primeP5642131912054248604967

private theorem hprime_8621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (2725946744344375768987353882911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP29.primeP2725946744344375768987353882911

private theorem hprime_8622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (4061551978586655544541432926867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP4061551978586655544541432926867

private theorem hprime_8623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (7596497, 1), (9134925615437, 1), (24309676602401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP7596497
  · exact FacP16.primeP9134925615437
  · exact FacP17.primeP24309676602401

private theorem hprime_8624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (907, 1), (265672263442217905880190819511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP907
  · exact FacP28.primeP265672263442217905880190819511

private theorem hprime_8625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (916931, 1), (2999801027, 1), (613176661211358347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP916931
  · exact FacP12.primeP2999801027
  · exact FacP21.primeP613176661211358347

private theorem hprime_8626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5309, 1), (10954324127775343468865984119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP5309
  · exact FacP27.primeP10954324127775343468865984119

private theorem hprime_8627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (8119779393883, 1), (12217308526464928499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP16.primeP8119779393883
  · exact FacP22.primeP12217308526464928499

private theorem hprime_8628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (26993, 1), (57169631, 1), (47510268871413800401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP26993
  · exact FacP9.primeP57169631
  · exact FacP22.primeP47510268871413800401

private theorem hprime_8629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (13723, 1), (255203353, 1), (661285577, 1), (5557871003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP1.primeP13723
  · exact FacP10.primeP255203353
  · exact FacP11.primeP661285577
  · exact FacP12.primeP5557871003

private theorem hprime_8630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (331, 1), (2207, 1), (226657, 1), (11327067093654803219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP331
  · exact FacP0.primeP2207
  · exact FacP4.primeP226657
  · exact FacP22.primeP11327067093654803219

private theorem hprime_8631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (2039, 1), (118125306369786479616737624633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2039
  · exact FacP28.primeP118125306369786479616737624633

private theorem hprime_8632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (991511, 1), (220601674390757987700271357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP991511
  · exact FacP26.primeP220601674390757987700271357

private theorem hprime_8633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1393933, 1), (8008088675462608974286723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP6.primeP1393933
  · exact FacP26.primeP8008088675462608974286723

private theorem hprime_8634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (499, 1), (4129, 1), (6983, 1), (362631594274832110931, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP0.primeP4129
  · exact FacP0.primeP6983
  · exact FacP23.primeP362631594274832110931

private theorem hprime_8635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (439, 1), (42178823517382798576573517861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP439
  · exact FacP28.primeP42178823517382798576573517861

private theorem hprime_8636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (75403, 1), (7952591, 1), (90632956448232579103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP3.primeP75403
  · exact FacP7.primeP7952591
  · exact FacP23.primeP90632956448232579103

private theorem hprime_8637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (32497, 1), (15736965451, 1), (22108890622183153, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP2.primeP32497
  · exact FacP13.primeP15736965451
  · exact FacP20.primeP22108890622183153

private theorem hprime_8638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5527, 1), (9539, 1), (4563694783592060413092709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5527
  · exact FacP1.primeP9539
  · exact FacP26.primeP4563694783592060413092709

private theorem hprime_8639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (939971, 1), (597089858567, 1), (8357659001093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP5.primeP939971
  · exact FacP15.primeP597089858567
  · exact FacP16.primeP8357659001093

private theorem hprime_8640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (155797, 1), (96366444929, 1), (3866447500355017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP155797
  · exact FacP14.primeP96366444929
  · exact FacP19.primeP3866447500355017

private theorem hprime_8641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1683322780465762104891219202874059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1683322780465762104891219202874059

private theorem hprime_8642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (12520289, 1), (22439611, 1), (7690656367803179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP8.primeP12520289
  · exact FacP8.primeP22439611
  · exact FacP19.primeP7690656367803179

private theorem hprime_8643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (263376290687941, 1), (491452438941157783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP263376290687941
  · exact FacP21.primeP491452438941157783

private theorem hprime_8644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (19391, 1), (82703987, 1), (15658970374034412281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP19391
  · exact FacP9.primeP82703987
  · exact FacP22.primeP15658970374034412281

private theorem hprime_8645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1871, 1), (109323420029, 1), (8224917994267781551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1871
  · exact FacP14.primeP109323420029
  · exact FacP22.primeP8224917994267781551

private theorem hprime_8646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (93287797, 1), (156555602471, 1), (313830057091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP9.primeP93287797
  · exact FacP14.primeP156555602471
  · exact FacP15.primeP313830057091

private theorem hprime_8647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (16020083, 1), (78953041511, 1), (69983084107897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP8.primeP16020083
  · exact FacP14.primeP78953041511
  · exact FacP17.primeP69983084107897

private theorem hprime_8648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (2397888933169, 1), (17105655808372891121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP16.primeP2397888933169
  · exact FacP22.primeP17105655808372891121

private theorem hprime_8649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (203819323889341, 1), (8250487970200750279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP203819323889341
  · exact FacP22.primeP8250487970200750279

private theorem hprime_8650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (614997286253701644895638542951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP28.primeP614997286253701644895638542951

private theorem hprime_8651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (311, 1), (10131318571019, 1), (800033662094603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP16.primeP10131318571019
  · exact FacP18.primeP800033662094603

private theorem hprime_8652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (470653, 1), (3572017050965583691119664303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP470653
  · exact FacP27.primeP3572017050965583691119664303

private theorem hprime_8653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1979, 1), (96765416887, 1), (8778508355637469193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1979
  · exact FacP14.primeP96765416887
  · exact FacP22.primeP8778508355637469193

private theorem hprime_8654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2019084787, 1), (4645566641, 1), (179200045783667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP2019084787
  · exact FacP12.primeP4645566641
  · exact FacP18.primeP179200045783667

private theorem hprime_8655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 5), (13, 1), (53, 1), (24799, 1), (28223626825008428158156811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP24799
  · exact FacP26.primeP28223626825008428158156811

private theorem hprime_8656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (146677, 1), (7976598899, 1), (596674082918699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP3.primeP146677
  · exact FacP12.primeP7976598899
  · exact FacP18.primeP596674082918699

private theorem hprime_8657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (11127028451459629148136521127389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP29.primeP11127028451459629148136521127389

private theorem hprime_8658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (27883, 1), (19059396250283807880157243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP1.primeP27883
  · exact FacP26.primeP19059396250283807880157243

private theorem hprime_8659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (241, 1), (379, 1), (467, 1), (20357, 1), (2349209, 1), (13498596384551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP241
  · exact FacP0.primeP379
  · exact FacP0.primeP467
  · exact FacP1.primeP20357
  · exact FacP6.primeP2349209
  · exact FacP17.primeP13498596384551

private theorem hprime_8660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (344954405657977, 1), (4868976099834549817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP344954405657977
  · exact FacP22.primeP4868976099834549817

private theorem hprime_8661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (601, 1), (535957, 1), (13133386877292261566491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP397
  · exact FacP0.primeP601
  · exact FacP5.primeP535957
  · exact FacP24.primeP13133386877292261566491

private theorem hprime_8662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10280567824451, 1), (163349443885740967609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP10280567824451
  · exact FacP23.primeP163349443885740967609

private theorem hprime_8663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1777, 1), (4354809384298902851942499871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1777
  · exact FacP27.primeP4354809384298902851942499871

private theorem hprime_8664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2270941, 1), (10613063, 1), (3666732381909401407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP6.primeP2270941
  · exact FacP8.primeP10613063
  · exact FacP21.primeP3666732381909401407

private theorem hprime_8665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (383, 1), (2297, 1), (23293, 1), (1222850254622295508669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP383
  · exact FacP0.primeP2297
  · exact FacP1.primeP23293
  · exact FacP23.primeP1222850254622295508669

private theorem hprime_8666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (113, 1), (2195690383974991027432141069459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP113
  · exact FacP28.primeP2195690383974991027432141069459

private theorem hprime_8667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (257, 1), (159323335462509390466983593357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP28.primeP159323335462509390466983593357

private theorem hprime_8668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (476382727, 1), (3523587011089089871096607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP476382727
  · exact FacP25.primeP3523587011089089871096607

private theorem hprime_8669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2003, 1), (169957, 1), (4930212447411951752109859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2003
  · exact FacP4.primeP169957
  · exact FacP26.primeP4930212447411951752109859

private theorem hprime_8670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3581, 1), (17627, 1), (1243559, 1), (21369607976656349873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3581
  · exact FacP1.primeP17627
  · exact FacP6.primeP1243559
  · exact FacP22.primeP21369607976656349873

private theorem hprime_8671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1677292295980497653809170518213489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1677292295980497653809170518213489

private theorem hprime_8672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (129008772622821976418011819171003, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP129008772622821976418011819171003

private theorem hprime_8673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (319411, 1), (5250199427726807309790828749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP319411
  · exact FacP27.primeP5250199427726807309790828749

private theorem hprime_8674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (29021, 1), (68111, 1), (413889647, 1), (10096248806309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP29021
  · exact FacP3.primeP68111
  · exact FacP11.primeP413889647
  · exact FacP16.primeP10096248806309

private theorem hprime_8675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (7610333, 1), (42939313, 1), (76573998198191113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP7.primeP7610333
  · exact FacP9.primeP42939313
  · exact FacP20.primeP76573998198191113

private theorem hprime_8676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (587, 1), (30307, 1), (1080841, 1), (2470889, 1), (179115879167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP587
  · exact FacP2.primeP30307
  · exact FacP6.primeP1080841
  · exact FacP6.primeP2470889
  · exact FacP14.primeP179115879167

private theorem hprime_8677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (15400703, 1), (2053772320655005590733351, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP15400703
  · exact FacP25.primeP2053772320655005590733351

private theorem hprime_8678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (170002818998699, 1), (92127714206030863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP18.primeP170002818998699
  · exact FacP20.primeP92127714206030863

private theorem hprime_8679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (63611, 1), (829512471387994202677776631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP63611
  · exact FacP27.primeP829512471387994202677776631

private theorem hprime_8680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1529401, 1), (6475279, 1), (4984052375856899491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP6.primeP1529401
  · exact FacP7.primeP6475279
  · exact FacP22.primeP4984052375856899491

private theorem hprime_8681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1674441402508027036718608533726289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1674441402508027036718608533726289

private theorem hprime_8682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (294979, 1), (320057, 1), (2047696457, 1), (509448242227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP294979
  · exact FacP4.primeP320057
  · exact FacP12.primeP2047696457
  · exact FacP15.primeP509448242227

private theorem hprime_8683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (778620187, 1), (2150249519861324279848207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP778620187
  · exact FacP25.primeP2150249519861324279848207

private theorem hprime_8684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (10093, 1), (4196259517, 1), (1363032431406394811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP1.primeP10093
  · exact FacP12.primeP4196259517
  · exact FacP21.primeP1363032431406394811

private theorem hprime_8685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (3229, 1), (66947, 1), (571400099, 1), (41950188453809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3229
  · exact FacP3.primeP66947
  · exact FacP11.primeP571400099
  · exact FacP17.primeP41950188453809

private theorem hprime_8686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2179, 1), (15042257, 1), (865487087, 1), (58990272000269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2179
  · exact FacP8.primeP15042257
  · exact FacP11.primeP865487087
  · exact FacP17.primeP58990272000269

private theorem hprime_8687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5043738818997343, 1), (303348996443268163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5043738818997343
  · exact FacP21.primeP303348996443268163

private theorem hprime_8688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (157, 1), (17107136369019011692101452669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP157
  · exact FacP27.primeP17107136369019011692101452669

private theorem hprime_8689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (349, 1), (43980244240511511531469168579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP349
  · exact FacP28.primeP43980244240511511531469168579

private theorem hprime_8690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11504625957824323, 1), (145393377748089293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP11504625957824323
  · exact FacP20.primeP145393377748089293

private theorem hprime_8691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (2923903, 1), (120739391, 1), (5270198926239217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP7.primeP2923903
  · exact FacP10.primeP120739391
  · exact FacP19.primeP5270198926239217

private theorem hprime_8692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (491, 1), (6948301, 1), (70034616301524348515597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP7.primeP6948301
  · exact FacP24.primeP70034616301524348515597

private theorem hprime_8693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1901, 1), (18329, 1), (7195679, 1), (18579256248411181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP1901
  · exact FacP1.primeP18329
  · exact FacP7.primeP7195679
  · exact FacP20.primeP18579256248411181

private theorem hprime_8694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (8568559012399, 1), (121748854336611947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP16.primeP8568559012399
  · exact FacP20.primeP121748854336611947

private theorem hprime_8695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (109, 1), (419, 1), (983408287, 1), (610317400697204297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP109
  · exact FacP0.primeP419
  · exact FacP11.primeP983408287
  · exact FacP21.primeP610317400697204297

private theorem hprime_8696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (2061457556255054220368547490469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP811
  · exact FacP28.primeP2061457556255054220368547490469

private theorem hprime_8697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (624014401, 1), (12982315223, 1), (206357734115983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP624014401
  · exact FacP13.primeP12982315223
  · exact FacP18.primeP206357734115983

private theorem hprime_8698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (15559, 1), (94447, 1), (996409515901, 1), (1141647574943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP15559
  · exact FacP3.primeP94447
  · exact FacP15.primeP996409515901
  · exact FacP15.primeP1141647574943

private theorem hprime_8699 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (43, 1), (59, 1), (30553, 1), (4248401710133113468778971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP59
  · exact FacP2.primeP30553
  · exact FacP25.primeP4248401710133113468778971

private theorem hprime_8700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (40283, 1), (567365987329, 1), (881110431794569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP2.primeP40283
  · exact FacP15.primeP567365987329
  · exact FacP18.primeP881110431794569

private theorem hprime_8701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5879, 1), (284254173638870272589251915721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5879
  · exact FacP28.primeP284254173638870272589251915721

private theorem hprime_8702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (55103, 1), (4331562056528887589512516579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55103
  · exact FacP27.primeP4331562056528887589512516579

private theorem hprime_8703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61522469, 1), (27148467673222813485662161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP61522469
  · exact FacP26.primeP27148467673222813485662161

private theorem hprime_8704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (139615986857, 1), (11962340926812191189887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP139615986857
  · exact FacP24.primeP11962340926812191189887

private theorem hprime_8705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (14049397, 1), (252623185040976306300377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP8.primeP14049397
  · exact FacP25.primeP252623185040976306300377

private theorem hprime_8706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (523389559211, 1), (245398498999412415313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP523389559211
  · exact FacP23.primeP245398498999412415313

private theorem hprime_8707 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (53854636838301592229585813372669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP53854636838301592229585813372669

private theorem hprime_8708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (7535333136157510353688025216203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP7535333136157510353688025216203

private theorem hprime_8709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (151, 1), (347, 1), (1249, 1), (2709467, 1), (4726819, 1), (3613871431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP347
  · exact FacP0.primeP1249
  · exact FacP6.primeP2709467
  · exact FacP7.primeP4726819
  · exact FacP12.primeP3613871431

private theorem hprime_8710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (53, 1), (2417, 1), (72244565666677, 1), (105021084043181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2417
  · exact FacP17.primeP72244565666677
  · exact FacP17.primeP105021084043181

private theorem hprime_8711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (115733, 1), (17638391, 1), (194557057, 1), (102470103149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP115733
  · exact FacP8.primeP17638391
  · exact FacP10.primeP194557057
  · exact FacP14.primeP102470103149

private theorem hprime_8712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89003, 1), (251680579, 1), (67707078282062217347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP89003
  · exact FacP10.primeP251680579
  · exact FacP22.primeP67707078282062217347

private theorem hprime_8713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (3467, 1), (5039, 1), (415709317, 1), (2032929231065483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP0.primeP3467
  · exact FacP0.primeP5039
  · exact FacP11.primeP415709317
  · exact FacP19.primeP2032929231065483

private theorem hprime_8714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (659, 1), (32713501, 1), (11053374307872807101753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP659
  · exact FacP9.primeP32713501
  · exact FacP24.primeP11053374307872807101753

private theorem hprime_8715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (9675889, 1), (7379867617, 1), (139866081922759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP8.primeP9675889
  · exact FacP12.primeP7379867617
  · exact FacP18.primeP139866081922759

private theorem hprime_8716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23473, 1), (525773, 1), (135131053948488047584091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23473
  · exact FacP5.primeP525773
  · exact FacP25.primeP135131053948488047584091

private theorem hprime_8717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (307, 1), (1328358712841, 1), (31213427185445587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP307
  · exact FacP15.primeP1328358712841
  · exact FacP20.primeP31213427185445587

private theorem hprime_8718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (45863, 1), (10784150303, 1), (116254787925740389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP2.primeP45863
  · exact FacP13.primeP10784150303
  · exact FacP20.primeP116254787925740389

private theorem hprime_8719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (479, 1), (1657, 1), (161598508118631820129301231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP0.primeP1657
  · exact FacP26.primeP161598508118631820129301231

private theorem hprime_8720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (491, 1), (857, 1), (17455861662756695048543011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP491
  · exact FacP0.primeP857
  · exact FacP26.primeP17455861662756695048543011

private theorem hprime_8721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1666756102472113470955938764311009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1666756102472113470955938764311009

private theorem hprime_8722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1459, 1), (1543, 1), (8917879796750952643592279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1459
  · exact FacP0.primeP1543
  · exact FacP26.primeP8917879796750952643592279

private theorem hprime_8723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1847908589, 1), (5742697710941664447643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP12.primeP1847908589
  · exact FacP24.primeP5742697710941664447643

private theorem hprime_8724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (101833, 1), (3418693, 1), (165003774739283562559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP101833
  · exact FacP7.primeP3418693
  · exact FacP23.primeP165003774739283562559

private theorem hprime_8725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (8387, 1), (171346932938616667034917883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP8387
  · exact FacP26.primeP171346932938616667034917883

private theorem hprime_8726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22859497, 1), (28346027, 1), (2569947033736545311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP22859497
  · exact FacP8.primeP28346027
  · exact FacP21.primeP2569947033736545311

private theorem hprime_8727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3557, 1), (3851, 1), (13989433, 1), (8689559257832642689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3557
  · exact FacP0.primeP3851
  · exact FacP8.primeP13989433
  · exact FacP22.primeP8689559257832642689

private theorem hprime_8728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1207121, 1), (1266868936704440364229812529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1207121
  · exact FacP27.primeP1266868936704440364229812529

private theorem hprime_8729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (67, 1), (431, 1), (2089, 1), (3863, 1), (17327, 1), (1865457654298993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP431
  · exact FacP0.primeP2089
  · exact FacP0.primeP3863
  · exact FacP1.primeP17327
  · exact FacP19.primeP1865457654298993

private theorem hprime_8730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2971, 1), (560255094748817529969533074609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2971
  · exact FacP28.primeP560255094748817529969533074609

private theorem hprime_8731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (887, 1), (6258583, 1), (37929131, 1), (129591595337999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP887
  · exact FacP7.primeP6258583
  · exact FacP9.primeP37929131
  · exact FacP18.primeP129591595337999

private theorem hprime_8732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (52671323, 1), (2708790967, 1), (402257066717531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP52671323
  · exact FacP12.primeP2708790967
  · exact FacP18.primeP402257066717531

private theorem hprime_8733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (247927039057746544994612532437573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP29.primeP247927039057746544994612532437573

private theorem hprime_8734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (830633359532133738687035253629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP28.primeP830633359532133738687035253629

private theorem hprime_8735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4591, 1), (11691775631031321895082950309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP4591
  · exact FacP27.primeP11691775631031321895082950309

private theorem hprime_8736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (9911997413, 1), (167861541403923541165993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP9911997413
  · exact FacP25.primeP167861541403923541165993

private theorem hprime_8737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (32425421371573, 1), (199639876381001519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP17.primeP32425421371573
  · exact FacP20.primeP199639876381001519

private theorem hprime_8738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (6047, 1), (48751, 1), (133447, 1), (222533, 1), (1172304647053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP6047
  · exact FacP2.primeP48751
  · exact FacP3.primeP133447
  · exact FacP4.primeP222533
  · exact FacP15.primeP1172304647053

private theorem hprime_8739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (557, 1), (3547, 1), (37853, 1), (30935789, 1), (5406406679711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP557
  · exact FacP0.primeP3547
  · exact FacP2.primeP37853
  · exact FacP9.primeP30935789
  · exact FacP16.primeP5406406679711

private theorem hprime_8740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (1604066628903468163956890471497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP1604066628903468163956890471497

private theorem hprime_8741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2753, 1), (94547699, 1), (213982829, 1), (29860075471043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2753
  · exact FacP9.primeP94547699
  · exact FacP10.primeP213982829
  · exact FacP17.primeP29860075471043

private theorem hprime_8742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (386651, 1), (2337248027, 1), (1840243322195665567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP386651
  · exact FacP12.primeP2337248027
  · exact FacP21.primeP1840243322195665567

private theorem hprime_8743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (12919, 1), (218533445946775998446493629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP12919
  · exact FacP26.primeP218533445946775998446493629

private theorem hprime_8744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (2683, 1), (838602923, 1), (1960270024643098913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP2683
  · exact FacP11.primeP838602923
  · exact FacP21.primeP1960270024643098913

private theorem hprime_8745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1662671603019385058910670832519459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1662671603019385058910670832519459

private theorem hprime_8746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (238331, 1), (996552284681623090658814217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP238331
  · exact FacP27.primeP996552284681623090658814217

private theorem hprime_8747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (219979, 1), (7556867509902403130002266491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP219979
  · exact FacP27.primeP7556867509902403130002266491

private theorem hprime_8748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (1014611021, 1), (1907145944782353833801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP11.primeP1014611021
  · exact FacP23.primeP1907145944782353833801

private theorem hprime_8749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2657, 1), (625569895234652742008962249837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2657
  · exact FacP28.primeP625569895234652742008962249837

private theorem hprime_8750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (857, 1), (171268589, 1), (595796018315364806557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP10.primeP171268589
  · exact FacP23.primeP595796018315364806557

private theorem hprime_8751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (227, 1), (15602365935837465196704777343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP227
  · exact FacP27.primeP15602365935837465196704777343

private theorem hprime_8752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (383, 1), (3463, 1), (103511, 1), (229190089, 1), (3105189313547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP383
  · exact FacP0.primeP3463
  · exact FacP3.primeP103511
  · exact FacP10.primeP229190089
  · exact FacP16.primeP3105189313547

private theorem hprime_8753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1528889660851447357340035757104339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1528889660851447357340035757104339

private theorem hprime_8754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (222619, 1), (7027873, 1), (1061249471967522002107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP222619
  · exact FacP7.primeP7027873
  · exact FacP23.primeP1061249471967522002107

private theorem hprime_8755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (2029, 1), (5701, 1), (24851, 1), (134305333074308563747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP2029
  · exact FacP0.primeP5701
  · exact FacP1.primeP24851
  · exact FacP23.primeP134305333074308563747

private theorem hprime_8756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (147607, 1), (11246390523412457099793380377, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP147607
  · exact FacP27.primeP11246390523412457099793380377

private theorem hprime_8757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (654439, 1), (2973284593, 1), (65623868701464959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP654439
  · exact FacP12.primeP2973284593
  · exact FacP20.primeP65623868701464959

private theorem hprime_8758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (40531, 1), (43245975638815979504205727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP947
  · exact FacP2.primeP40531
  · exact FacP26.primeP43245975638815979504205727

private theorem hprime_8759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (1749047, 1), (624655007863818543727813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP6.primeP1749047
  · exact FacP25.primeP624655007863818543727813

private theorem hprime_8760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (649760317, 1), (134423170461727311286543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP11.primeP649760317
  · exact FacP25.primeP134423170461727311286543

private theorem hprime_8761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5839, 1), (284187729181361150763279203951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5839
  · exact FacP28.primeP284187729181361150763279203951

private theorem hprime_8762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (233064688499, 1), (31363382838936882133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP14.primeP233064688499
  · exact FacP22.primeP31363382838936882133

private theorem hprime_8763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (309521, 1), (315324961056089747025798127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP309521
  · exact FacP27.primeP315324961056089747025798127

private theorem hprime_8764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1500127, 1), (27888611419, 1), (39655675052942843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1500127
  · exact FacP13.primeP27888611419
  · exact FacP20.primeP39655675052942843

private theorem hprime_8765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (349, 1), (701, 1), (4682811097, 1), (49924081128446797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP349
  · exact FacP0.primeP701
  · exact FacP12.primeP4682811097
  · exact FacP20.primeP49924081128446797

private theorem hprime_8766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (193, 1), (230859272576903, 1), (2863524445202557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP18.primeP230859272576903
  · exact FacP19.primeP2863524445202557

private theorem hprime_8767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (963709896649, 1), (15229872506412599257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP15.primeP963709896649
  · exact FacP22.primeP15229872506412599257

private theorem hprime_8768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (14057, 1), (44207, 1), (116035516367493850436957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP14057
  · exact FacP2.primeP44207
  · exact FacP25.primeP116035516367493850436957

private theorem hprime_8769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (43571701, 1), (106021566547231374141601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP9.primeP43571701
  · exact FacP24.primeP106021566547231374141601

private theorem hprime_8770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (431, 1), (9221, 1), (482852702621, 1), (123454411744247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP431
  · exact FacP0.primeP9221
  · exact FacP15.primeP482852702621
  · exact FacP18.primeP123454411744247

private theorem hprime_8771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (52713291098965560856959216529091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP52713291098965560856959216529091

private theorem hprime_8772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1559, 1), (121727, 1), (1142393807, 1), (7648390184153189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1559
  · exact FacP3.primeP121727
  · exact FacP11.primeP1142393807
  · exact FacP19.primeP7648390184153189

private theorem hprime_8773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (307, 1), (5526437894555115586292135987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP27.primeP5526437894555115586292135987

private theorem hprime_8774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1553, 1), (3823, 1), (168617, 1), (19205489, 1), (86223089643337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1553
  · exact FacP0.primeP3823
  · exact FacP4.primeP168617
  · exact FacP8.primeP19205489
  · exact FacP17.primeP86223089643337

private theorem hprime_8775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (14827, 1), (5724160051373, 1), (2790079247615237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP14827
  · exact FacP16.primeP5724160051373
  · exact FacP19.primeP2790079247615237

private theorem hprime_8776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (277, 1), (1217, 1), (117925449491, 1), (468462246728899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP277
  · exact FacP0.primeP1217
  · exact FacP14.primeP117925449491
  · exact FacP18.primeP468462246728899

private theorem hprime_8777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (39799, 1), (81869, 1), (785092501, 1), (1229421570697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP2.primeP39799
  · exact FacP3.primeP81869
  · exact FacP11.primeP785092501
  · exact FacP15.primeP1229421570697

private theorem hprime_8778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (487, 1), (78467, 1), (6195845540008294513250653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP487
  · exact FacP3.primeP78467
  · exact FacP26.primeP6195845540008294513250653

private theorem hprime_8779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (206830469, 1), (18385942339, 1), (435743221686979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP206830469
  · exact FacP13.primeP18385942339
  · exact FacP18.primeP435743221686979

private theorem hprime_8780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61, 1), (74217171954743, 1), (8926579865048213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP74217171954743
  · exact FacP19.primeP8926579865048213

private theorem hprime_8781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (367, 1), (499, 1), (3761, 1), (33029, 1), (328813, 1), (430081, 1), (36548663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP0.primeP499
  · exact FacP0.primeP3761
  · exact FacP2.primeP33029
  · exact FacP4.primeP328813
  · exact FacP5.primeP430081
  · exact FacP9.primeP36548663

private theorem hprime_8782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (261697, 1), (466194026317, 1), (39132172651553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP4.primeP261697
  · exact FacP15.primeP466194026317
  · exact FacP17.primeP39132172651553

private theorem hprime_8783 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (4639, 1), (147673, 1), (1397512283, 1), (104582964167953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4639
  · exact FacP3.primeP147673
  · exact FacP11.primeP1397512283
  · exact FacP17.primeP104582964167953

private theorem hprime_8784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (113, 1), (1618977663967, 1), (10394601129259229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP113
  · exact FacP15.primeP1618977663967
  · exact FacP19.primeP10394601129259229

private theorem hprime_8785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (411919, 1), (671603, 1), (337410761, 1), (28664434993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP5.primeP411919
  · exact FacP5.primeP671603
  · exact FacP10.primeP337410761
  · exact FacP13.primeP28664434993

private theorem hprime_8786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (79379, 1), (2701987, 1), (4414961, 1), (1748224775724563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP79379
  · exact FacP6.primeP2701987
  · exact FacP7.primeP4414961
  · exact FacP19.primeP1748224775724563

private theorem hprime_8787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (1019, 1), (29283228629, 1), (210915442123083343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP1019
  · exact FacP13.primeP29283228629
  · exact FacP20.primeP210915442123083343

private theorem hprime_8788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1654694683570295105681748676941209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1654694683570295105681748676941209

private theorem hprime_8789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8093, 1), (204398736661044128891982999473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8093
  · exact FacP28.primeP204398736661044128891982999473

private theorem hprime_8790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (5659, 1), (11491, 1), (93904253, 1), (301312666476313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP5659
  · exact FacP1.primeP11491
  · exact FacP9.primeP93904253
  · exact FacP18.primeP301312666476313

private theorem hprime_8791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (6863014740012453431553228942049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP29.primeP6863014740012453431553228942049

private theorem hprime_8792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (340447627915859, 1), (693994028582422103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP340447627915859
  · exact FacP21.primeP693994028582422103

private theorem hprime_8793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (40085966353231, 1), (41257454783822019719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP40085966353231
  · exact FacP22.primeP41257454783822019719

private theorem hprime_8794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (70139155270427, 1), (386507513986023737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP17.primeP70139155270427
  · exact FacP21.primeP386507513986023737

private theorem hprime_8795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (158898072863, 1), (68907906420383203253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP14.primeP158898072863
  · exact FacP22.primeP68907906420383203253

private theorem hprime_8796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (7528290710359879319987488769503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP7528290710359879319987488769503

private theorem hprime_8797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (73259, 1), (369809904710897943337847861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP3.primeP73259
  · exact FacP27.primeP369809904710897943337847861

private theorem hprime_8798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (229, 1), (21023, 1), (20738791, 1), (70602563, 1), (187992677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP1.primeP21023
  · exact FacP8.primeP20738791
  · exact FacP9.primeP70602563
  · exact FacP10.primeP187992677

private theorem hprime_8799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (92861, 1), (1215583, 1), (2090896043836492242949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP92861
  · exact FacP6.primeP1215583
  · exact FacP23.primeP2090896043836492242949

def facTablePart_21 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 1910082747731, Q := 1769116527360, lo := 2805534, hi := 5611065, k := 2301328717415, N0 := 41685789268422089116750831397484005785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (87298769, 1), (406722994243, 1), (2863815235681, 1)], hprime := hprime_8400, heq := rfl },
  { C := 3380195, D := 1824768, P := 1910002763947, Q := 1769042446080, lo := 2807260, hi := 5614517, k := 2299817189215, N0 := 41682298188168402576116808018871885985, pe := [(5, 1), (7, 1), (13, 3), (23, 1), (53, 1), (195543277, 1), (2274086396365275477961, 1)], hprime := hprime_8401, heq := rfl },
  { C := 3380195, D := 1824768, P := 1909942776109, Q := 1768986885120, lo := 2808556, hi := 5617110, k := 2298683543065, N0 := 41679679973915802493151142107576578535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (97055186573, 1), (17808131774530919328433, 1)], hprime := hprime_8402, heq := rfl },
  { C := 3380195, D := 1824768, P := 1909882788271, Q := 1768931324160, lo := 2809854, hi := 5619705, k := 2297549896915, N0 := 41677061841895486543765349015707370285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (31, 1), (53, 1), (101180433422169412976684748439, 1)], hprime := hprime_8403, heq := rfl },
  { C := 3380195, D := 1824768, P := 1909822800433, Q := 1768875763200, lo := 2811153, hi := 5622303, k := 2296416250765, N0 := 41674443792107454727959428743264261235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (367, 1), (9001, 1), (2035600724090932038859831, 1)], hprime := hprime_8404, heq := rfl },
  { C := 3380195, D := 1824768, P := 188233011829, Q := 174341207040, lo := 2815871, hi := 5631739, k := 225956606785, N0 := 404832384668285325659669790941236415, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (31, 1), (13114039, 1), (67130485861, 1), (83381391307, 1)], hprime := hprime_8405, heq := rfl },
  { C := 3380195, D := 1824768, P := 1909582849081, Q := 1768653519360, lo := 2816361, hi := 5632719, k := 2291881666165, N0 := 41663972415278168800534475847752817035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22181527, 1), (141396983983, 1), (550860741820049, 1)], hprime := hprime_8406, heq := rfl },
  { C := 3380195, D := 1824768, P := 1909402885567, Q := 1768486836480, lo := 2820280, hi := 5640558, k := 2288480727715, N0 := 41656119746095187757554425780093275485, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (41, 1), (53, 1), (733, 1), (198886759938357847911458467, 1)], hprime := hprime_8407, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799705125811, Q := 1666884360960, lo := 28239533, hi := 56479063, k := 215419801415, N0 := 37007200457314116525863301584136089785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (1847, 1), (22705759323283, 1), (66411676222609, 1)], hprime := hprime_8408, heq := rfl },
  { C := 3380195, D := 1824768, P := 1908823003133, Q := 1767949747200, lo := 2832990, hi := 5665977, k := 2277522148265, N0 := 41630821735393199686008700395832603735, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (246811, 1), (162665236842085560262505893, 1)], hprime := hprime_8409, heq := rfl },
  { C := 3380195, D := 1824768, P := 1908743019349, Q := 1767875665920, lo := 2834753, hi := 5669502, k := 2276010620065, N0 := 41627332957643468885611115961151261535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (2089, 1), (16747, 1), (5575783, 1), (15024315745371029, 1)], hprime := hprime_8410, heq := rfl },
  { C := 3380195, D := 1824768, P := 1908703027457, Q := 1767838625280, lo := 2835635, hi := 5671267, k := 2275254855965, N0 := 41625588623590126241132238956761323235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (227, 1), (5705547539, 1), (102519524648553500701, 1)], hprime := hprime_8411, heq := rfl },
  { C := 3380195, D := 1824768, P := 1908623043673, Q := 1767764544000, lo := 2837401, hi := 5674799, k := 2273743327765, N0 := 41622100065126486463614315373882912235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (197, 1), (6317, 1), (60302009343751973124168607, 1)], hprime := hprime_8412, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799645137973, Q := 1666828800000, lo := 28387983, hi := 56775964, k := 214286155265, N0 := 37004733440821276718423792990961844735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (50881729, 1), (972851290936669968515611, 1)], hprime := hprime_8413, heq := rfl },
  { C := 3380195, D := 1824768, P := 1908523063943, Q := 1767671942400, lo := 2839612, hi := 5679221, k := 2271853917515, N0 := 41617739572627647075666592943850146485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1613, 1), (1069933669832148498911474709203, 1)], hprime := hprime_8414, heq := rfl },
  { C := 3380195, D := 1824768, P := 1908503067997, Q := 1767653422080, lo := 2840055, hi := 5680106, k := 2271476035465, N0 := 41616867501538640575937006064318959735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (58664430401, 1), (39275836691292031361, 1)], hprime := hprime_8415, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799625142027, Q := 1666810279680, lo := 28437817, hi := 56875630, k := 213908273215, N0 := 37003911120264171034517261864220673985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (43, 1), (53, 1), (743, 1), (12113, 1), (165059, 1), (14284577, 1), (73116761323, 1)], hprime := hprime_8416, heq := rfl },
  { C := 3380195, D := 1824768, P := 1908323104483, Q := 1767486739200, lo := 2844045, hi := 5688087, k := 2268075097015, N0 := 41609019272899002746270088245668774985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (991, 1), (41621, 1), (124425045469, 1), (336206604232621, 1)], hprime := hprime_8417, heq := rfl },
  { C := 3380195, D := 1824768, P := 1908043161239, Q := 1767227454720, lo := 2850276, hi := 5700549, k := 2262784748315, N0 := 41596812388281537845272607630835373285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (257, 1), (397, 1), (107057, 1), (151049, 1), (61498894646895691, 1)], hprime := hprime_8418, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907983173401, Q := 1767171893760, lo := 2851615, hi := 5703227, k := 2261651102165, N0 := 41594196860283552792582787154125973035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (85555117, 1), (617730403, 1), (1717698393780661, 1)], hprime := hprime_8419, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907903189617, Q := 1767097812480, lo := 2853403, hi := 5706802, k := 2260139573965, N0 := 41590709617536459152342828682065149235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1724682132180653499993482425132289, 1)], hprime := hprime_8420, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907843201779, Q := 1767042251520, lo := 2854745, hi := 5709487, k := 2259005927815, N0 := 41588094281413803744672711450683313785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6143, 1), (56487540696761, 1), (4969910536456133, 1)], hprime := hprime_8421, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907723226103, Q := 1766931129600, lo := 2857433, hi := 5714863, k := 2256738635515, N0 := 41582863855865345330072095446197940485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (1987, 1), (2459, 1), (8069, 1), (19398193, 1), (25333764912691, 1)], hprime := hprime_8422, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907683234211, Q := 1766894088960, lo := 2858331, hi := 5716658, k := 2255982871415, N0 := 41581120453777889532831777061970459785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1724284489063980490683465770763859, 1)], hprime := hprime_8423, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907543262589, Q := 1766764446720, lo := 2861476, hi := 5722949, k := 2253337697065, N0 := 41575018834284788710020217585165624535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5730521, 1), (300850737186779076542257429, 1)], hprime := hprime_8424, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907483274751, Q := 1766708885760, lo := 2862826, hi := 5725649, k := 2252204050915, N0 := 41572403991555838103829337270340384285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (13350823, 1), (929100765059, 1), (2622232207079, 1)], hprime := hprime_8425, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907443282859, Q := 1766671845120, lo := 2863727, hi := 5727451, k := 2251448286815, N0 := 41570660808754473329468679737915834785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (419, 1), (1277, 1), (34303631, 1), (716940895431622513, 1)], hprime := hprime_8426, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907303311237, Q := 1766542202880, lo := 2866885, hi := 5733768, k := 2248803112465, N0 := 41564559956762691086735933242421258735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (131, 1), (34159, 1), (13281938925617453921810429, 1)], hprime := hprime_8427, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907243323399, Q := 1766486641920, lo := 2868241, hi := 5736479, k := 2247669466315, N0 := 41561945442962877014864544205300415285, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (61, 1), (1343893, 1), (47491921, 1), (2749593307847143, 1)], hprime := hprime_8428, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799525162297, Q := 1666717678080, lo := 28689647, hi := 57379290, k := 212018862965, N0 := 36999799654532449504284394262891652235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (479, 1), (1223, 1), (292807, 1), (688058443195014873187, 1)], hprime := hprime_8429, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907203331507, Q := 1766449601280, lo := 2869146, hi := 5738288, k := 2246913702215, N0 := 41560202479447603263383547524678796985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (557, 1), (599, 1), (5165452484289319347979910473, 1)], hprime := hprime_8430, heq := rfl },
  { C := 3380195, D := 1824768, P := 1907143343669, Q := 1766394040320, lo := 2870504, hi := 5741004, k := 2245780056065, N0 := 41557588102701596080811946519934785535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (2459, 1), (31091, 1), (188595343841, 1), (9193810115417, 1)], hprime := hprime_8431, heq := rfl },
  { C := 3380195, D := 1824768, P := 1906783416641, Q := 1766060674560, lo := 2878681, hi := 5757358, k := 2238978179165, N0 := 41541903569103519790559669699418800035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (359, 1), (619, 1), (953, 1), (105449, 1), (108190501364534989, 1)], hprime := hprime_8432, heq := rfl },
  { C := 3380195, D := 1824768, P := 1906723428803, Q := 1766005113600, lo := 2880048, hi := 5760094, k := 2237844533015, N0 := 41539289767983501543047178430657482985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2081, 1), (6356747, 1), (4490211477473250752813, 1)], hprime := hprime_8433, heq := rfl },
  { C := 3380195, D := 1824768, P := 1906703432857, Q := 1765986593280, lo := 2880505, hi := 5761006, k := 2237466650965, N0 := 41538418519217336379116319745387288235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (97327, 1), (57648893914586025041453501, 1)], hprime := hprime_8434, heq := rfl },
  { C := 3380195, D := 1824768, P := 1906603453127, Q := 1765893991680, lo := 2882788, hi := 5765573, k := 2235577240715, N0 := 41534062412440317448761814351413146485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (152093, 1), (72128726796261769401479039, 1)], hprime := hprime_8435, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799445178513, Q := 1666643596800, lo := 28894366, hi := 57788728, k := 210507334765, N0 := 36996510646411640547257845820680633235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (2591, 1), (169373, 1), (16467959, 1), (7320219958860593, 1)], hprime := hprime_8436, heq := rfl },
  { C := 3380195, D := 1824768, P := 1906303513937, Q := 1765616186880, lo := 2889661, hi := 5779319, k := 2229909009965, N0 := 41520995462647329550696178493259041235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1013, 1), (7321, 1), (232167079702193101655153093, 1)], hprime := hprime_8437, heq := rfl },
  { C := 3380195, D := 1824768, P := 1906283517991, Q := 1765597666560, lo := 2890120, hi := 5780238, k := 2229531127915, N0 := 41520124405756494031785023053316411285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (331, 1), (887, 1), (35115858882997416356588741, 1)], hprime := hprime_8438, heq := rfl },
  { C := 3380195, D := 1824768, P := 1906183538261, Q := 1765505064960, lo := 2892420, hi := 5784837, k := 2227641717665, N0 := 41515769258356123326529033885980093535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1277, 1), (43961, 1), (45001792559, 1), (681455576232383, 1)], hprime := hprime_8439, heq := rfl },
  { C := 3380195, D := 1824768, P := 1906103554477, Q := 1765430983680, lo := 2894262, hi := 5788522, k := 2226130189465, N0 := 41512285304900395029483988190963237735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (89, 1), (452390353, 1), (3288839516992763358409, 1)], hprime := hprime_8440, heq := rfl },
  { C := 3380195, D := 1824768, P := 1906003574747, Q := 1765338382080, lo := 2896569, hi := 5793135, k := 2224240779215, N0 := 41507930568661444992127363120757415985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (5717, 1), (60081851374703, 1), (294770077158017, 1)], hprime := hprime_8441, heq := rfl },
  { C := 3380195, D := 1824768, P := 1905943586909, Q := 1765282821120, lo := 2897955, hi := 5795907, k := 2223107133065, N0 := 41505317836561120481153218504535388535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (557, 1), (90991367, 1), (381567244852168784399, 1)], hprime := hprime_8442, heq := rfl },
  { C := 3380195, D := 1824768, P := 1905743627449, Q := 1765097617920, lo := 2902585, hi := 5805166, k := 2219328312565, N0 := 41496609323459868631538484590761569035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (1499333496890617, 1), (5946614603628689, 1)], hprime := hprime_8443, heq := rfl },
  { C := 3380195, D := 1824768, P := 1905683639611, Q := 1765042056960, lo := 2903977, hi := 5807950, k := 2218194666415, N0 := 41493996947699442032743788858719304785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (172351, 1), (9983531598171428024960170709, 1)], hprime := hprime_8444, heq := rfl },
  { C := 3380195, D := 1824768, P := 1905523672043, Q := 1764893894400, lo := 2907696, hi := 5815388, k := 2215171610015, N0 := 41487031014362804644570645134911973985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17939, 1), (707348937499, 1), (135579227280937499, 1)], hprime := hprime_8445, heq := rfl },
  { C := 3380195, D := 1824768, P := 1905443688259, Q := 1764819813120, lo := 2909559, hi := 5819115, k := 2213660081815, N0 := 41483548266980576973363734124811239785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1462477, 1), (178694757193, 1), (6582453118059719, 1)], hprime := hprime_8446, heq := rfl },
  { C := 3380195, D := 1824768, P := 1905403696367, Q := 1764782772480, lo := 2910492, hi := 5820980, k := 2212904317715, N0 := 41481806948110985893480193832711605485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (383, 1), (723754949, 1), (269806397575126607579, 1)], hprime := hprime_8447, heq := rfl },
  { C := 3380195, D := 1824768, P := 1905383700421, Q := 1764764252160, lo := 2910958, hi := 5821913, k := 2212526435665, N0 := 41480936302381571042468402489899471535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (491, 1), (23899, 1), (3409036156828343913897607, 1)], hprime := hprime_8448, heq := rfl },
  { C := 3380195, D := 1824768, P := 1905343708529, Q := 1764727211520, lo := 2911892, hi := 5823780, k := 2211770671565, N0 := 41479195038333502718304777410750570035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13020767, 1), (132101115810011590019034527, 1)], hprime := hprime_8449, heq := rfl },
  { C := 3380195, D := 1824768, P := 75925921627, Q := 70322503680, lo := 2911905, hi := 5823806, k := 88136315215, N0 := 65866381272509189095905446484151985, pe := [(5, 1), (13, 1), (23, 1), (34372003, 1), (162000541723, 1), (7912273725287, 1)], hprime := hprime_8450, heq := rfl },
  { C := 3380195, D := 1824768, P := 1905043769339, Q := 1764449406720, lo := 2918914, hi := 5837824, k := 2206102440815, N0 := 41466136722930348846125787592336880785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (5965139, 1), (93500130334167259168507, 1)], hprime := hprime_8451, heq := rfl },
  { C := 3380195, D := 1824768, P := 1904983781501, Q := 1764393845760, lo := 2920322, hi := 5840642, k := 2204968794665, N0 := 41463525306546570472429608086932440535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (3487643118655712041769900572513, 1)], hprime := hprime_8452, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799325202837, Q := 1666532474880, lo := 29207017, hi := 58414030, k := 208240042465, N0 := 36991577408338040890317599222117768735, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (89, 1), (479, 1), (47591, 1), (81553, 1), (69706560126090241, 1)], hprime := hprime_8453, heq := rfl },
  { C := 3380195, D := 1824768, P := 1904903797717, Q := 1764319764480, lo := 2922203, hi := 5844403, k := 2203457266465, N0 := 41460043545951752404181170909944896735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (353, 1), (574593119, 1), (8476320341531284788827, 1)], hprime := hprime_8454, heq := rfl },
  { C := 3380195, D := 1824768, P := 1904843809879, Q := 1764264203520, lo := 2923615, hi := 5847227, k := 2202323620315, N0 := 41457432321443303675504694649868021285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (15213764546886619489395281330743, 1)], hprime := hprime_8455, heq := rfl },
  { C := 3380195, D := 1824768, P := 1904683842311, Q := 1764116040960, lo := 2927388, hi := 5854773, k := 2199300563915, N0 := 41450469458111940607646802851301727285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (197, 1), (257, 1), (479, 1), (12310657, 1), (74458819, 1), (590253613, 1)], hprime := hprime_8456, heq := rfl },
  { C := 3380195, D := 1824768, P := 188177466751, Q := 174289758720, lo := 2935890, hi := 5871777, k := 216655557475, N0 := 404593492656129334949224614756256925, pe := [(5, 2), (7, 1), (107, 1), (1097, 1), (289717, 1), (2706167, 1), (25122442809899131, 1)], hprime := hprime_8457, heq := rfl },
  { C := 3380195, D := 1824768, P := 1904323915283, Q := 1763782675200, lo := 2935915, hi := 5871827, k := 2192498687015, N0 := 41434805153655761178043239609606144985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (42347407, 1), (455891195727487296702293, 1)], hprime := hprime_8458, heq := rfl },
  { C := 3380195, D := 1824768, P := 1903704040957, Q := 1763208545280, lo := 2950725, hi := 5901446, k := 2180784343465, N0 := 41407834679916763210827481399366235735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (37929383, 1), (45270936268219030570914283, 1)], hprime := hprime_8459, heq := rfl },
  { C := 3380195, D := 1824768, P := 1903644053119, Q := 1763152984320, lo := 2952166, hi := 5904330, k := 2179650697315, N0 := 41405225100053997153748461527811344285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1036342508828821, 1), (8674235405480269, 1)], hprime := hprime_8460, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799205227161, Q := 1666421352960, lo := 29526551, hi := 59053098, k := 205972750165, N0 := 36986644499193577767696843901259301035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5521, 1), (653659, 1), (5447339, 1), (11568499, 1), (6744150571, 1)], hprime := hprime_8461, heq := rfl },
  { C := 3380195, D := 1824768, P := 1903524077443, Q := 1763041862400, lo := 2955054, hi := 5910105, k := 2177383405015, N0 := 41400006187025317440330040242979858985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (18757147, 1), (53189809, 1), (11548661673216757, 1)], hprime := hprime_8462, heq := rfl },
  { C := 3380195, D := 1824768, P := 1903484085551, Q := 1763004821760, lo := 2956018, hi := 5912033, k := 2176627640915, N0 := 41398266622444454543483786765303674285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (65033, 1), (25143840877, 1), (1049855391196136099, 1)], hprime := hprime_8463, heq := rfl },
  { C := 3380195, D := 1824768, P := 1903304122037, Q := 1762838138880, lo := 2960364, hi := 5920725, k := 2173226702465, N0 := 41390439034108134242364946622604388735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1553, 1), (239711, 1), (4610556488969480596155883, 1)], hprime := hprime_8464, heq := rfl },
  { C := 3380195, D := 1824768, P := 1903284126091, Q := 1762819618560, lo := 2960848, hi := 5921693, k := 2172848820415, N0 := 41389569347755367616451671506430078785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (449, 1), (10111, 1), (8876383, 1), (2505406706628555371, 1)], hprime := hprime_8465, heq := rfl },
  { C := 3380195, D := 1824768, P := 187011020113, Q := 173209344000, lo := 29631007, hi := 59262012, k := 21333521965, N0 := 399593047290784330252442973927918035, pe := [(5, 1), (7, 1), (2711, 1), (103888933823489, 1), (40536950246948119, 1)], hprime := hprime_8466, heq := rfl },
  { C := 3380195, D := 1824768, P := 1903184146361, Q := 1762727016960, lo := 2963269, hi := 5926535, k := 2170959410165, N0 := 41385221053045341376185083957935361035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (677, 1), (3929, 1), (743777, 1), (1283441, 1), (96554078239627, 1)], hprime := hprime_8467, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799165235269, Q := 1666384312320, lo := 29634631, hi := 59269259, k := 205216986065, N0 := 36985000269240787067783145744907455535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (89, 1), (22882921, 1), (32742290397373100582707, 1)], hprime := hprime_8468, heq := rfl },
  { C := 3380195, D := 1824768, P := 1903004182847, Q := 1762560334080, lo := 2967638, hi := 5935273, k := 2167558471715, N0 := 41377394698193283078764336106627563485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (797, 1), (8389, 1), (256629962245001490191011583, 1)], hprime := hprime_8469, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799145239323, Q := 1666365792000, lo := 29688970, hi := 59377937, k := 204839104015, N0 := 36984178167969772406756275469969215985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (52021, 1), (108247, 1), (706508629, 1), (385493154608693, 1)], hprime := hprime_8470, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902924199063, Q := 1762486252800, lo := 2969584, hi := 5939165, k := 2166046943515, N0 := 41373916555818966888030302984388384485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (7523, 1), (7864123194017086572349370417, 1)], hprime := hprime_8471, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902824219333, Q := 1762393651200, lo := 2972020, hi := 5944038, k := 2164157533265, N0 := 41369569083431781983562443630154658735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5325786838067, 1), (322114259581341241367, 1)], hprime := hprime_8472, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902744235549, Q := 1762319569920, lo := 2973973, hi := 5947942, k := 2162646005065, N0 := 41366091269986602327147901785619876535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (28111, 1), (9168067535059, 1), (6655843789300241, 1)], hprime := hprime_8473, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902624259873, Q := 1762208448000, lo := 2976906, hi := 5953809, k := 2160378712765, N0 := 41360874823926446621125665083571367235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (245021621539210607630850182657927, 1)], hprime := hprime_8474, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902584267981, Q := 1762171407360, lo := 2977885, hi := 5955767, k := 2159622948665, N0 := 41359136081668425060078139800156174535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (7304762855639, 1), (2077780314851210587, 1)], hprime := hprime_8475, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799105247431, Q := 1666328751360, lo := 29798252, hi := 59596502, k := 204083339915, N0 := 36982533992838504462562492526568103285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (5385077, 1), (793273657408584383764813, 1)], hprime := hprime_8476, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902444296359, Q := 1762041765120, lo := 2981318, hi := 5962632, k := 2156977774315, N0 := 41353050771578344063941356176194347285, pe := [(5, 1), (7, 1), (13, 1), (31, 2), (53, 1), (311, 1), (5737682489226957840300412129, 1)], hprime := hprime_8477, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902324320683, Q := 1761930643200, lo := 2984267, hi := 5968530, k := 2154710482015, N0 := 41347835147841029693717847668406829985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (388387497718699, 1), (4414690565482153361, 1)], hprime := hprime_8478, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902224340953, Q := 1761838041600, lo := 2986729, hi := 5973454, k := 2152821071765, N0 := 41343489045991913682247868637941424235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10711, 1), (3759934933, 1), (42570574363522590403, 1)], hprime := hprime_8479, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902104365277, Q := 1761726919680, lo := 2989689, hi := 5979375, k := 2150553779465, N0 := 41338274025291349624943427472611967735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (26293, 1), (65196597635309228828775723673, 1)], hprime := hprime_8480, heq := rfl },
  { C := 3380195, D := 1824768, P := 1902044377439, Q := 1761671358720, lo := 2991171, hi := 5982340, k := 2149420133315, N0 := 41335666638289493796661016119086388285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1381, 1), (1167317, 1), (1063298474754562226406167, 1)], hprime := hprime_8481, heq := rfl },
  { C := 3380195, D := 1824768, P := 1901684450411, Q := 1761337992960, lo := 3000099, hi := 6000196, k := 2142618256415, N0 := 41320024043156325632143877205880994785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (57698916012403, 1), (2284348143783887581, 1)], hprime := hprime_8482, heq := rfl },
  { C := 3380195, D := 1824768, P := 1799025263647, Q := 1666254670080, lo := 30019263, hi := 60038523, k := 202571811715, N0 := 36979245752219014085614757065667343485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (353, 1), (140131052309298330546279373873, 1)], hprime := hprime_8483, heq := rfl },
  { C := 3380195, D := 1824768, P := 1901424503113, Q := 1761097228800, lo := 3006582, hi := 6013162, k := 2137705789765, N0 := 41308728454427398948475318336828098235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (938921, 1), (12289787221, 1), (11419255545937633, 1)], hprime := hprime_8484, heq := rfl },
  { C := 3380195, D := 1824768, P := 1901204547707, Q := 1760893505280, lo := 3012092, hi := 6024180, k := 2133549087215, N0 := 41299171854653346226593903209468691985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (41, 1), (53, 1), (947, 1), (380533, 1), (1915492351, 1), (1952026909309, 1)], hprime := hprime_8485, heq := rfl },
  { C := 3380195, D := 1824768, P := 1901084572031, Q := 1760782383360, lo := 3015106, hi := 6030208, k := 2131281794915, N0 := 41293959629850442711005137904626608285, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (53, 1), (2243, 1), (2531, 1), (1002100660247673404455123, 1)], hprime := hprime_8486, heq := rfl },
  { C := 3380195, D := 1824768, P := 1789367221729, Q := 1657309355520, lo := 301594418, hi := 603188832, k := 20054781565, N0 := 36583265295199228002023725618927260035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1517033601293768525897728617828209, 1)], hprime := hprime_8487, heq := rfl },
  { C := 3380195, D := 1824768, P := 1900904608517, Q := 1760615700480, lo := 3019639, hi := 6039274, k := 2127880856465, N0 := 41286141909388218439471036093059226735, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (7746843116812674269027845662809, 1)], hprime := hprime_8488, heq := rfl },
  { C := 3380195, D := 1824768, P := 1900824624733, Q := 1760541619200, lo := 3021658, hi := 6043313, k := 2126369328265, N0 := 41282667604520495149131067877371343735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14827, 1), (27933703997, 1), (4133316599385832531, 1)], hprime := hprime_8489, heq := rfl },
  { C := 3380195, D := 1824768, P := 188140436699, Q := 174255459840, lo := 3021796, hi := 6043589, k := 210454857935, N0 := 404434270484701461392916688398825265, pe := [(5, 1), (7, 1), (191226103, 1), (25479038989, 1), (2371645025855537, 1)], hprime := hprime_8490, heq := rfl },
  { C := 3380195, D := 1824768, P := 1900584673381, Q := 1760319375360, lo := 3027733, hi := 6055464, k := 2121834743665, N0 := 41272245567061689369629806637519419535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2225061326240483, 1), (24812307426647833, 1)], hprime := hprime_8491, heq := rfl },
  { C := 3380195, D := 1824768, P := 1900544681489, Q := 1760282334720, lo := 3028749, hi := 6057494, k := 2121078979565, N0 := 41270508688735441503059398594429142035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 2), (149, 1), (3086786677740809926353188021, 1)], hprime := hprime_8492, heq := rfl },
  { C := 3380195, D := 1824768, P := 1900244742299, Q := 1760004529920, lo := 3036385, hi := 6072767, k := 2115410748815, N0 := 41257483266245941062829536546455132785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (359, 1), (431, 1), (19031263167990018053167991, 1)], hprime := hprime_8493, heq := rfl },
  { C := 3380195, D := 1824768, P := 1900124766623, Q := 1759893408000, lo := 3039451, hi := 6078898, k := 2113143456515, N0 := 41252273672876129821796701463248223485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (343199422720307, 1), (383416433417683529, 1)], hprime := hprime_8494, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899924807163, Q := 1759708204800, lo := 3044575, hi := 6089148, k := 2109364636015, N0 := 41243591748213414496340845830579811985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (28037505904571615174788051672199, 1)], hprime := hprime_8495, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899884815271, Q := 1759671164160, lo := 3045602, hi := 6091202, k := 2108608871915, N0 := 41241855472923916942689505129947595285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 1), (53, 1), (2399, 1), (8443, 1), (215946980114110950212957, 1)], hprime := hprime_8496, heq := rfl },
  { C := 3380195, D := 1824768, P := 1798865296079, Q := 1666106507520, lo := 30471329, hi := 60942655, k := 199548755315, N0 := 36972669709552215377478607847471686285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (229, 1), (8293, 1), (78191, 1), (356034129702026240173, 1)], hprime := hprime_8497, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899584876081, Q := 1759393359360, lo := 3053329, hi := 6106656, k := 2102940641165, N0 := 41228834573210043849352648150409042035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (631, 1), (26615722681, 1), (777096360001248149, 1)], hprime := hprime_8498, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899504892297, Q := 1759319278080, lo := 3055397, hi := 6110791, k := 2101429112965, N0 := 41225362680489321810688949304553402235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (677, 1), (36293, 1), (4777280357, 1), (29905839029611, 1)], hprime := hprime_8499, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899444904459, Q := 1759263717120, lo := 3056950, hi := 6113896, k := 2100295466815, N0 := 41222758856886445104201026792825454785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 2), (53, 1), (131, 1), (468227703974269425414925181, 1)], hprime := hprime_8500, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899384916621, Q := 1759208156160, lo := 3058504, hi := 6117005, k := 2099161820665, N0 := 41220155115515852531292977100523606535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14223565588081, 1), (120174929423003750189, 1)], hprime := hprime_8501, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899284936891, Q := 1759115554560, lo := 3061098, hi := 6122193, k := 2097272410415, N0 := 41215815729303274095512611656522968785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (2219731, 1), (720275397687838951311181, 1)], hprime := hprime_8502, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899224949053, Q := 1759059993600, lo := 3062657, hi := 6125311, k := 2096138764265, N0 := 41213212207218772545484222816024051735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (2713, 1), (1397483, 1), (291005672044833945659, 1)], hprime := hprime_8503, heq := rfl },
  { C := 3380195, D := 1824768, P := 1798805308241, Q := 1666050946560, lo := 30644405, hi := 61288807, k := 198415109165, N0 := 36970203844311353440157318726262830035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (4180153, 1), (785336025965699875320659, 1)], hprime := hprime_8504, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899104973377, Q := 1758948871680, lo := 3065780, hi := 6131556, k := 2093871471965, N0 := 41208005409746621846167063593304515235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1361, 1), (13184447, 1), (63015222251, 1), (1511223893117, 1)], hprime := hprime_8505, heq := rfl },
  { C := 3380195, D := 1824768, P := 1899084977431, Q := 1758930351360, lo := 3066301, hi := 6132598, k := 2093493589915, N0 := 41207137642147151670450820930405853285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (113, 1), (1163224086145737505811960443411, 1)], hprime := hprime_8506, heq := rfl },
  { C := 3380195, D := 1824768, P := 1898905013917, Q := 1758763668480, lo := 3070999, hi := 6141995, k := 2090092651465, N0 := 41199328144913340756904001061448391735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (50745379, 1), (33667151024378964180783791, 1)], hprime := hprime_8507, heq := rfl },
  { C := 3380195, D := 1824768, P := 1898745046349, Q := 1758615505920, lo := 3075188, hi := 6150373, k := 2087069595065, N0 := 41192386990904988954132533591372286535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (109, 1), (4967, 1), (6055703, 1), (12707514408946079561, 1)], hprime := hprime_8508, heq := rfl },
  { C := 3380195, D := 1824768, P := 1898625070673, Q := 1758504384000, lo := 3078338, hi := 6156673, k := 2084802302765, N0 := 41187181509149384392093339479470337235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (659, 1), (1493, 1), (4519, 1), (236616599, 1), (7151813468581, 1)], hprime := hprime_8509, heq := rfl },
  { C := 3380195, D := 1824768, P := 1898485099051, Q := 1758374741760, lo := 3082021, hi := 6164040, k := 2082157128415, N0 := 41181108862831059967256970047127786785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (16553, 1), (5429757754239124548849626737, 1)], hprime := hprime_8510, heq := rfl },
  { C := 3380195, D := 1824768, P := 1898425111213, Q := 1758319180800, lo := 3083603, hi := 6167203, k := 2081023482265, N0 := 41178506437177013531626885465643525735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1787, 1), (4679, 1), (144460391, 1), (201956995240470289, 1)], hprime := hprime_8511, heq := rfl },
  { C := 3380195, D := 1824768, P := 1898385119321, Q := 1758282140160, lo := 3084658, hi := 6169314, k := 2080267718165, N0 := 41176771532425584870973425088779629035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149730937, 1), (412643207917, 1), (27636229024021, 1)], hprime := hprime_8512, heq := rfl },
  { C := 3380195, D := 1824768, P := 1798725324457, Q := 1665976865280, lo := 30878274, hi := 61756544, k := 196903580965, N0 := 36966916151907090620408735394869398235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (136213421, 1), (274487264485069731756149, 1)], hprime := hprime_8513, heq := rfl },
  { C := 3380195, D := 1824768, P := 1898205155807, Q := 1758115457280, lo := 3089417, hi := 6178830, k := 2076866779715, N0 := 41168964913321718632722153899735639485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (109, 1), (17732105362267, 1), (28492738137997423, 1)], hprime := hprime_8514, heq := rfl },
  { C := 3380195, D := 1824768, P := 1898145167969, Q := 1758059896320, lo := 3091006, hi := 6182009, k := 2075733133565, N0 := 41166362871418331487131475808906508035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (83, 1), (226762871, 1), (1024964359, 1), (12641493579901, 1)], hprime := hprime_8515, heq := rfl },
  { C := 3380195, D := 1824768, P := 1898125172023, Q := 1758041376000, lo := 3091536, hi := 6183070, k := 2075355251515, N0 := 41165495542391043357174554849613708485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (27481, 1), (77747, 1), (798968963774992580367877, 1)], hprime := hprime_8516, heq := rfl },
  { C := 3380195, D := 1824768, P := 1897845228779, Q := 1757782091520, lo := 3098980, hi := 6197957, k := 2070064902815, N0 := 41153353895385657762876177646152338785, pe := [(5, 1), (7, 1), (13, 1), (17, 2), (53, 1), (67, 1), (353, 1), (1301, 1), (28388694289, 1), (6760018791829, 1)], hprime := hprime_8517, heq := rfl },
  { C := 3380195, D := 1824768, P := 1897785240941, Q := 1757726530560, lo := 3100580, hi := 6201157, k := 2068931256665, N0 := 41150752346875975418764736471879802535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (131264461464699518074497955220593, 1)], hprime := hprime_8518, heq := rfl },
  { C := 3380195, D := 1824768, P := 1897605277427, Q := 1757559847680, lo := 3105391, hi := 6210779, k := 2065530318215, N0 := 41142948194740633187909649865618788985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12022511, 1), (141909986751163351977751949, 1)], hprime := hprime_8519, heq := rfl },
  { C := 3380195, D := 1824768, P := 1798665336619, Q := 1665921304320, lo := 31056045, hi := 62112087, k := 195769934815, N0 := 36964450478541558328107149518988106785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1532840575514889418540624072941659, 1)], hprime := hprime_8520, heq := rfl },
  { C := 3380195, D := 1824768, P := 1897585281481, Q := 1757541327360, lo := 3105926, hi := 6211850, k := 2065152436165, N0 := 41142081112410197458692347364604287035, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (31, 1), (53, 1), (341830979880809695134778552999, 1)], hprime := hprime_8521, heq := rfl },
  { C := 3380195, D := 1824768, P := 1897285342291, Q := 1757263522560, lo := 3113982, hi := 6227962, k := 2059484205415, N0 := 41129075973884116634831114108401413785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1705539123942944915398346013203459, 1)], hprime := hprime_8522, heq := rfl },
  { C := 3380195, D := 1824768, P := 1897185362561, Q := 1757170920960, lo := 3116678, hi := 6233352, k := 2057594795165, N0 := 41124741384554779324543329797589896035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (15797, 1), (687609143451823743929071121, 1)], hprime := hprime_8523, heq := rfl },
  { C := 3380195, D := 1824768, P := 1798625344727, Q := 1665884263680, lo := 31175707, hi := 62351411, k := 195014170715, N0 := 36962806741982472429672688279192856485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1091, 1), (200703471664678593967568533547, 1)], hprime := hprime_8524, heq := rfl },
  { C := 3380195, D := 1824768, P := 1897045390939, Q := 1757041278720, lo := 3120459, hi := 6240915, k := 2054949620815, N0 := 41118673343244366380179838253108900785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (7523, 1), (24439, 1), (104204704887397782248423, 1)], hprime := hprime_8525, heq := rfl },
  { C := 3380195, D := 1824768, P := 1896945411209, Q := 1756948677120, lo := 3123166, hi := 6246330, k := 2053060210565, N0 := 41114339302130256627091206071804711035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1397437, 1), (5332256790209, 1), (228803548452173, 1)], hprime := hprime_8526, heq := rfl },
  { C := 3380195, D := 1824768, P := 1798605348781, Q := 1665865743360, lo := 31235887, hi := 62471771, k := 194636288665, N0 := 36961984887408310169385436462532914535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (601, 1), (5807, 1), (38501, 1), (11406954548730253794287, 1)], hprime := hprime_8527, heq := rfl },
  { C := 3380195, D := 1824768, P := 1896745451749, Q := 1756763473920, lo := 3128596, hi := 6257188, k := 2049281390065, N0 := 41105671905171071567412881871080491535, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (18731523129861297203378901860399, 1)], hprime := hprime_8528, heq := rfl },
  { C := 3380195, D := 1824768, P := 1896625476073, Q := 1756652352000, lo := 3131863, hi := 6263722, k := 2047014097765, N0 := 41100471905567742577365209054251822235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (239362301, 1), (7120390154549218644367789, 1)], hprime := hprime_8529, heq := rfl },
  { C := 3380195, D := 1824768, P := 1896585484181, Q := 1756615311360, lo := 3132953, hi := 6265904, k := 2046258333665, N0 := 41098738645461996588309205065909909535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89699005086290464743082390444711, 1)], hprime := hprime_8530, heq := rfl },
  { C := 3380195, D := 1824768, P := 1896525496343, Q := 1756559750400, lo := 3134591, hi := 6269179, k := 2045124687515, N0 := 41096138823830281049375093099585456485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8167, 1), (654619621309, 1), (318758797197940213, 1)], hprime := hprime_8531, heq := rfl },
  { C := 3380195, D := 1824768, P := 1896325536883, Q := 1756374547200, lo := 3140062, hi := 6280122, k := 2041345867015, N0 := 41087473345624392439893801352136884985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (339243309260953, 1), (717485019940703309, 1)], hprime := hprime_8532, heq := rfl },
  { C := 3380195, D := 1824768, P := 1896225557153, Q := 1756281945600, lo := 3142806, hi := 6285608, k := 2039456456765, N0 := 41083140949155965358402625559354679235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (311, 1), (165710689, 1), (2542858001135633178707, 1)], hprime := hprime_8533, heq := rfl },
  { C := 3380195, D := 1824768, P := 1896145573369, Q := 1756207864320, lo := 3145004, hi := 6290005, k := 2037944928565, N0 := 41079675196445791960369430563981113035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (6679, 1), (1495063, 1), (10035057755694693805801, 1)], hprime := hprime_8534, heq := rfl },
  { C := 3380195, D := 1824768, P := 1896045593639, Q := 1756115262720, lo := 3147756, hi := 6295510, k := 2036055518315, N0 := 41075343211138785546777618868329403285, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (18233, 1), (5851330460683, 1), (325825519659869, 1)], hprime := hprime_8535, heq := rfl },
  { C := 3380195, D := 1824768, P := 1788407416321, Q := 1656420380160, lo := 3154367382, hi := 6308734761, k := 1916443165, N0 := 36544029641006004770145647223502104035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (241, 1), (349, 1), (270343, 1), (9520801921276139140901, 1)], hprime := hprime_8536, heq := rfl },
  { C := 3380195, D := 1824768, P := 1895805642287, Q := 1755893018880, lo := 3154383, hi := 6308764, k := 2031520933715, N0 := 41064947378367857001395829418927757485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (113, 1), (481801, 1), (1981621, 1), (928471006433982379, 1)], hprime := hprime_8537, heq := rfl },
  { C := 3380195, D := 1824768, P := 1895785646341, Q := 1755874498560, lo := 3154937, hi := 6309871, k := 2031143051665, N0 := 41064081118360262607977255112174247535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13862695303, 1), (122836424105465271281603, 1)], hprime := hprime_8538, heq := rfl },
  { C := 3380195, D := 1824768, P := 1895745654449, Q := 1755837457920, lo := 3156045, hi := 6312086, k := 2030387287565, N0 := 41062348625755835199000064105142594035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (213878548902511, 1), (346147703568681353, 1)], hprime := hprime_8539, heq := rfl },
  { C := 3380195, D := 1824768, P := 1895605682827, Q := 1755707815680, lo := 3159928, hi := 6319854, k := 2027742113215, N0 := 41056285189453333735109450448523153985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1702520638169327544478932218474939, 1)], hprime := hprime_8540, heq := rfl },
  { C := 3380195, D := 1824768, P := 1895545694989, Q := 1755652254720, lo := 3161596, hi := 6323189, k := 2026608467065, N0 := 41053686710948925711313261199491654535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1991765887, 1), (854725395018809617519907, 1)], hprime := hprime_8541, heq := rfl },
  { C := 3380195, D := 1824768, P := 1895445715259, Q := 1755559653120, lo := 3164379, hi := 6328756, k := 2024719056815, N0 := 41049356096179988190719329827608264785, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (1847, 1), (8353, 1), (263923111, 1), (1692525930042797, 1)], hprime := hprime_8542, heq := rfl },
  { C := 3380195, D := 1824768, P := 1895205763907, Q := 1755337409280, lo := 3171081, hi := 6342158, k := 2020184472215, N0 := 41038963552700424988532453155250586985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (191, 1), (4547, 1), (18047, 1), (351157, 1), (505277, 1), (578948497, 1)], hprime := hprime_8543, heq := rfl },
  { C := 3380195, D := 1824768, P := 1895085788231, Q := 1755226287360, lo := 3174443, hi := 6348882, k := 2017917179915, N0 := 41033767774354348188918251735628343285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (503, 1), (1861, 1), (388159, 1), (69466231, 1), (296982267031, 1)], hprime := hprime_8544, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894905824717, Q := 1755059604480, lo := 3179500, hi := 6358997, k := 2014516241465, N0 := 41025974723577363991345995751890721735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11519, 1), (24097, 1), (6129060184288128104328323, 1)], hprime := hprime_8545, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894845836879, Q := 1755004043520, lo := 3181189, hi := 6362376, k := 2013382595315, N0 := 41023377204449604192648322729497046285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (215239, 1), (8745119, 1), (903769029665945861399, 1)], hprime := hprime_8546, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894785849041, Q := 1754948482560, lo := 3182881, hi := 6365759, k := 2012248949165, N0 := 41020779767554128527530522526529470035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (36919, 1), (7958063, 1), (48653308915712708863, 1)], hprime := hprime_8547, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894705865257, Q := 1754874401280, lo := 3185139, hi := 6370275, k := 2010737420965, N0 := 41017316646277047404053257752791078235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2173228017531887, 1), (782662784679938647, 1)], hprime := hprime_8548, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894545897689, Q := 1754726238720, lo := 3189666, hi := 6379328, k := 2007714364565, N0 := 41010390842295067202858049908920157035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1831, 1), (771073374871, 1), (41535992522517821, 1)], hprime := hprime_8549, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894525901743, Q := 1754707718400, lo := 3190232, hi := 6380462, k := 2007336482515, N0 := 41009525157913461744498585338149341485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1279, 1), (2065489, 1), (123091177091, 1), (5229704122459, 1)], hprime := hprime_8550, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894405926067, Q := 1754596596480, lo := 3193638, hi := 6387272, k := 2005069190215, N0 := 41004331243499158639361501158852012985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (619, 1), (119677, 1), (6870125147072275913233, 1)], hprime := hprime_8551, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894345938229, Q := 1754541035520, lo := 3195343, hi := 6390683, k := 2003935544065, N0 := 41001734409640433287162768298342497535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (12979072735015086200240504167639, 1)], hprime := hprime_8552, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894285950391, Q := 1754485474560, lo := 3197051, hi := 6394098, k := 2002801897915, N0 := 40999137658013992068543908257259081285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (36277, 1), (36312621151, 1), (1290620301429401717, 1)], hprime := hprime_8553, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894245958499, Q := 1754448433920, lo := 3198190, hi := 6396377, k := 2002046133815, N0 := 40997406535947633552564597573995747785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3779, 1), (10301, 1), (271607257, 1), (160794603665778253, 1)], hprime := hprime_8554, heq := rfl },
  { C := 3380195, D := 1824768, P := 9381651529, Q := 8689274880, lo := 3203737, hi := 6407470, k := 9898387525, N0 := 1005639308219781203418866998482875, pe := [(5, 3), (13, 1), (23, 1), (911, 1), (1944812502103, 1), (15186752827789, 1)], hprime := hprime_8555, heq := rfl },
  { C := 3380195, D := 1824768, P := 1894006007147, Q := 1754226190080, lo := 3205044, hi := 6410085, k := 1997511549215, N0 := 40987020571050801036767546455726005985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (304354997, 1), (325789367, 1), (17141220479501161, 1)], hprime := hprime_8556, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893986011201, Q := 1754207669760, lo := 3205617, hi := 6411230, k := 1997133667165, N0 := 40986155133366047979147700343233488035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1699612487388183619288729021075409, 1)], hprime := hprime_8557, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893946019309, Q := 1754170629120, lo := 3206763, hi := 6413522, k := 1996377903065, N0 := 40984424285407303241767965724723818535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (383926063, 1), (632391373694517724606549, 1)], hprime := hprime_8558, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893826043633, Q := 1754059507200, lo := 3210205, hi := 6420407, k := 1994110610765, N0 := 40979231960817160052508422720997741235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61, 1), (67, 1), (3271, 1), (49261, 1), (201985171, 1), (311590924367, 1)], hprime := hprime_8559, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893686072011, Q := 1753929864960, lo := 3214232, hi := 6428460, k := 1991465436415, N0 := 40973174664525207229248312914860374785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (71437, 1), (437818249009, 1), (54324442863844823, 1)], hprime := hprime_8560, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893626084173, Q := 1753874304000, lo := 3215960, hi := 6431918, k := 1990331790265, N0 := 40970578817453891480008053887464049735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (130689736096122399017553880883153, 1)], hprime := hprime_8561, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893526104443, Q := 1753781702400, lo := 3218846, hi := 6437690, k := 1988442380015, N0 := 40966252588406774417007339551639283985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (107, 1), (2268073657317187276975138296311, 1)], hprime := hprime_8562, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893506108497, Q := 1753763182080, lo := 3219424, hi := 6438845, k := 1988064497965, N0 := 40965387370008112382267154290949697235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3271, 1), (4801, 1), (215273, 1), (502490651566300961983, 1)], hprime := hprime_8563, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893386132821, Q := 1753652060160, lo := 3222896, hi := 6445788, k := 1985797205665, N0 := 40960196251491469818845745972139741535, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (5303, 1), (334699, 1), (4714142243730142583099, 1)], hprime := hprime_8564, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893226165253, Q := 1753503897600, lo := 3227537, hi := 6455071, k := 1982774149265, N0 := 40953275271803492121003076867933306735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (1826239, 1), (12639817, 1), (1206071735908628623, 1)], hprime := hprime_8565, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893146181469, Q := 1753429816320, lo := 3229863, hi := 6459722, k := 1981262621065, N0 := 40949815001245594294961403167633020535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (67, 1), (691, 1), (334699, 1), (3535051288221227341313, 1)], hprime := hprime_8566, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893106189577, Q := 1753392775680, lo := 3231027, hi := 6462051, k := 1980506856965, N0 := 40948084920788168137660481530433610235, pe := [(5, 1), (7, 3), (13, 3), (53, 1), (205051780353524140581464818369, 1)], hprime := hprime_8567, heq := rfl },
  { C := 3380195, D := 1824768, P := 1893086193631, Q := 1753374255360, lo := 3231609, hi := 6463216, k := 1980128974915, N0 := 40947219894264835747939999515071588285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (349, 1), (1019, 1), (1579, 1), (177871551038090423003123, 1)], hprime := hprime_8568, heq := rfl },
  { C := 3380195, D := 1824768, P := 1892986213901, Q := 1753281653760, lo := 3234525, hi := 6469047, k := 1978239564665, N0 := 40942894898701980688637377470638310535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (4507, 1), (10613233, 1), (6020868709, 1), (256312053677, 1)], hprime := hprime_8569, heq := rfl },
  { C := 3380195, D := 1824768, P := 1892726266603, Q := 1753040889600, lo := 3242132, hi := 6484261, k := 1973327098015, N0 := 40931650979258251270988906807651077985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5437511, 1), (1548076278919, 1), (201641301277771, 1)], hprime := hprime_8570, heq := rfl },
  { C := 3380195, D := 1824768, P := 1892686274711, Q := 1753003848960, lo := 3243306, hi := 6486608, k := 1972571333915, N0 := 40929921282551484403727391661106797285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2551, 1), (44279, 1), (2146581293398035735810353, 1)], hprime := hprime_8571, heq := rfl },
  { C := 3380195, D := 1824768, P := 1892326347683, Q := 1752670483200, lo := 3253909, hi := 6507815, k := 1965769457015, N0 := 40914355656836265269971211730730254985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (130510393010530519689217409307103, 1)], hprime := hprime_8572, heq := rfl },
  { C := 3380195, D := 1824768, P := 1892186376061, Q := 1752540840960, lo := 3258052, hi := 6516102, k := 1963124282665, N0 := 40908303157427553572203683057782008535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (151, 1), (191, 1), (467, 1), (3071942961274328523888367, 1)], hprime := hprime_8573, heq := rfl },
  { C := 3380195, D := 1824768, P := 1892146384169, Q := 1752503800320, lo := 3259238, hi := 6518474, k := 1962368518565, N0 := 40906573954114491506421404827794323035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (953, 1), (1051, 1), (2617, 1), (647152304482600358876459, 1)], hprime := hprime_8574, heq := rfl },
  { C := 3380195, D := 1824768, P := 1892126388223, Q := 1752485280000, lo := 3259832, hi := 6519660, k := 1961990636515, N0 := 40905709366163341162460244516038163485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (89269, 1), (1490011, 1), (260261805158666401529, 1)], hprime := hprime_8575, heq := rfl },
  { C := 3380195, D := 1824768, P := 1892006412547, Q := 1752374158080, lo := 3263396, hi := 6526789, k := 1959723344215, N0 := 40900522030331768743712985890828770985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (61, 1), (127979, 1), (7008278368446310629772051, 1)], hprime := hprime_8576, heq := rfl },
  { C := 3380195, D := 1824768, P := 1891906432817, Q := 1752281556480, lo := 3266373, hi := 6532743, k := 1957833933965, N0 := 40896199501737437691806548429178469235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (10091, 1), (281354077, 1), (664428991144272373, 1)], hprime := hprime_8577, heq := rfl },
  { C := 3380195, D := 1824768, P := 1891846444979, Q := 1752225995520, lo := 3268162, hi := 6536320, k := 1956700287815, N0 := 40893606094223884572102516378089753785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (28195663, 1), (38061372631, 1), (1515015503321, 1)], hprime := hprime_8578, heq := rfl },
  { C := 3380195, D := 1824768, P := 1891606493627, Q := 1752003751680, lo := 3275338, hi := 6550672, k := 1952165703215, N0 := 40883233286492513429085116367995883985, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (53, 1), (149, 1), (21508792425137448124675996559, 1)], hprime := hprime_8579, heq := rfl },
  { C := 3380195, D := 1824768, P := 1798125446077, Q := 1665421255680, lo := 32753728, hi := 65507453, k := 185567119465, N0 := 36942263118704553708487153510230947735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (13999, 1), (1900621, 1), (57576292227710675125391, 1)], hprime := hprime_8580, heq := rfl },
  { C := 3380195, D := 1824768, P := 1891486517951, Q := 1751892629760, lo := 3278938, hi := 6557873, k := 1949898410915, N0 := 40878047376020532659055653279505544285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5351, 1), (785722669859, 1), (403179685481084851, 1)], hprime := hprime_8581, heq := rfl },
  { C := 3380195, D := 1824768, P := 1891306554437, Q := 1751725946880, lo := 3284355, hi := 6568706, k := 1946497472465, N0 := 40870269127054692505860504792465778735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (337729435621, 1), (5018238719117552785009, 1)], hprime := hprime_8582, heq := rfl },
  { C := 3380195, D := 1824768, P := 1891126590923, Q := 1751559264000, lo := 3289790, hi := 6579577, k := 1943096534015, N0 := 40862491618179409554884211680260905985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331, 1), (61231, 1), (83606151404235840895755199, 1)], hprime := hprime_8583, heq := rfl },
  { C := 3380195, D := 1824768, P := 1891106594977, Q := 1751540743680, lo := 3290395, hi := 6580787, k := 1942718651965, N0 := 40861627496211202634542330678585975235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (19237, 1), (31153, 1), (2827425522880390855387949, 1)], hprime := hprime_8584, heq := rfl },
  { C := 3380195, D := 1824768, P := 1891006615247, Q := 1751448142080, lo := 3293424, hi := 6586845, k := 1940829241715, N0 := 40857307023423974922132713702588153485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (4614325949, 1), (52453704183523683834173, 1)], hprime := hprime_8585, heq := rfl },
  { C := 3380195, D := 1824768, P := 1890886639571, Q := 1751337020160, lo := 3297067, hi := 6594131, k := 1938561949415, N0 := 40852122757597676823700707002619797785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4489031, 1), (1244157203, 1), (15964153620789277, 1)], hprime := hprime_8586, heq := rfl },
  { C := 3380195, D := 1824768, P := 1890286761191, Q := 1750781410560, lo := 3315409, hi := 6630815, k := 1927225487915, N0 := 40826206362403234346333042668343971285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (26465261, 1), (770721521742709653576193, 1)], hprime := hprime_8587, heq := rfl },
  { C := 3380195, D := 1824768, P := 1890226773353, Q := 1750725849600, lo := 3317255, hi := 6634507, k := 1926091841765, N0 := 40823615175161352833285576741759934235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (3517, 1), (64231, 1), (86598929647, 1), (3762415744547, 1)], hprime := hprime_8588, heq := rfl },
  { C := 3380195, D := 1824768, P := 1890046809839, Q := 1750559166720, lo := 3322806, hi := 6645610, k := 1922690903315, N0 := 40815842106829413095622415878564418285, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (113, 1), (439, 1), (7723, 1), (139187, 1), (843901, 1), (1213278849427, 1)], hprime := hprime_8589, heq := rfl },
  { C := 3380195, D := 1824768, P := 1890026813893, Q := 1750540646400, lo := 3323424, hi := 6646846, k := 1922313021265, N0 := 40814978478254910976759771793446082735, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (109, 1), (556859, 1), (3277559, 1), (71492928135934939, 1)], hprime := hprime_8590, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797965478509, Q := 1665273093120, lo := 33293190, hi := 66586377, k := 182544063065, N0 := 36935690365329120343545917069079258535, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (2209049, 1), (1839129264875229721439533, 1)], hprime := hprime_8591, heq := rfl },
  { C := 3380195, D := 1824768, P := 1889806858487, Q := 1750336922880, lo := 3330239, hi := 6660475, k := 1918156318715, N0 := 40805479166972137982189754199602452485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (25255525709812210757650532863117, 1)], hprime := hprime_8592, heq := rfl },
  { C := 3380195, D := 1824768, P := 1889786862541, Q := 1750318402560, lo := 3330860, hi := 6661716, k := 1917778436665, N0 := 40804615648040681374766940540385582535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (1974427554473432140710773544037, 1)], hprime := hprime_8593, heq := rfl },
  { C := 3380195, D := 1824768, P := 1889726874703, Q := 1750262841600, lo := 3332724, hi := 6665445, k := 1916644790515, N0 := 40802025146067834308218414775685705485, pe := [(5, 1), (7, 1), (13, 3), (41, 2), (53, 1), (31307, 1), (190238573880354124513093, 1)], hprime := hprime_8594, heq := rfl },
  { C := 3380195, D := 1824768, P := 1889606899027, Q := 1750151719680, lo := 3336459, hi := 6672916, k := 1914377498215, N0 := 40796844388818992575860981704564248985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (241, 1), (540181, 1), (54018761, 1), (34366895301955417, 1)], hprime := hprime_8595, heq := rfl },
  { C := 3380195, D := 1824768, P := 1889446931459, Q := 1750003557120, lo := 3341453, hi := 6682904, k := 1911354441815, N0 := 40789937224154749319436946263942479785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (32681584633811, 1), (51756233632907159969, 1)], hprime := hprime_8596, heq := rfl },
  { C := 3380195, D := 1824768, P := 1889186984161, Q := 1749762792960, lo := 3349603, hi := 6699202, k := 1906441975165, N0 := 40778714328764996720375959767561276035, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (1123, 1), (3559, 1), (17443, 1), (495018303997315586591, 1)], hprime := hprime_8597, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797905490671, Q := 1665217532160, lo := 33500124, hi := 67000245, k := 181410416915, N0 := 36933225733572520409922720239261890285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (43, 1), (53, 1), (197, 1), (259395545787708357926414657, 1)], hprime := hprime_8598, heq := rfl },
  { C := 3380195, D := 1824768, P := 1889146992269, Q := 1749725752320, lo := 3350860, hi := 6701717, k := 1905686211065, N0 := 40776987866528072440589442185110230535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (444901, 1), (55072453, 1), (69012867502677203653, 1)], hprime := hprime_8599, heq := rfl },
  { C := 3380195, D := 1824768, P := 1889027016593, Q := 1749614630400, lo := 3354639, hi := 6709274, k := 1903418918765, N0 := 40771808699103390624109550289560025235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (719, 1), (53189826331, 1), (391234194126471277, 1)], hprime := hprime_8600, heq := rfl },
  { C := 3380195, D := 1824768, P := 1889007020647, Q := 1749596110080, lo := 3355269, hi := 6710535, k := 1903041036715, N0 := 40770945536511831928866185514522918485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (167, 1), (2447, 1), (8392013183498438227047227, 1)], hprime := hprime_8601, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888947032809, Q := 1749540549120, lo := 3357162, hi := 6714322, k := 1901907390565, N0 := 40768356103558678598856006402362331035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (599743511687, 1), (3554652803822125399, 1)], hprime := hprime_8602, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888887044971, Q := 1749484988160, lo := 3359058, hi := 6718113, k := 1900773744415, N0 := 40765766752837809402425700109627842785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1690473429518466075157607302908059, 1)], hprime := hprime_8603, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888727077403, Q := 1749336825600, lo := 3364124, hi := 6728245, k := 1897750688015, N0 := 40758862219606658420557594890641247985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1123, 1), (1505064214220139452026773420793, 1)], hprime := hprime_8604, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888527117943, Q := 1749151622400, lo := 3370479, hi := 6740955, k := 1893971867515, N0 := 40750232375390561029021191561168996485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (111409, 1), (17575664411204168230259017, 1)], hprime := hprime_8605, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797845502833, Q := 1665161971200, lo := 33709660, hi := 67419317, k := 180276770765, N0 := 36930761184048204609879396228870621235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (25943, 1), (186282507136489, 1), (316890137350607, 1)], hprime := hprime_8606, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888307162537, Q := 1748947898880, lo := 3377499, hi := 6754995, k := 1889815164965, N0 := 40740740602067166945939515748051126235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 2), (213285651552744805011375764809, 1)], hprime := hprime_8607, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797825506887, Q := 1665143450880, lo := 33780092, hi := 67560182, k := 179898888715, N0 := 36929939685813940261771593296390442485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (127289339, 1), (12030932795837334842464501, 1)], hprime := hprime_8608, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888247174699, Q := 1748892337920, lo := 3379419, hi := 6758835, k := 1888681518815, N0 := 40738152128490661841027852862528362785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12473, 1), (1021807, 1), (212969727907, 1), (622381087967, 1)], hprime := hprime_8609, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888227178753, Q := 1748873817600, lo := 3380060, hi := 6760116, k := 1888303636765, N0 := 40737289322239001057963936971671019235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (186216721903, 1), (477455150991865176677, 1)], hprime := hprime_8610, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888187186861, Q := 1748836776960, lo := 3381341, hi := 6762680, k := 1887547872665, N0 := 40735563737146440869696062796431698535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (43, 1), (53, 1), (83, 1), (30139, 1), (10984913, 1), (46116120216213433, 1)], hprime := hprime_8611, heq := rfl },
  { C := 3380195, D := 1824768, P := 1888047215239, Q := 1748707134720, lo := 3385836, hi := 6771668, k := 1884902698315, N0 := 40729524477135474678288058051085423285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (332081, 1), (5086019784516471261853369639, 1)], hprime := hprime_8612, heq := rfl },
  { C := 3380195, D := 1824768, P := 1887947235509, Q := 1748614533120, lo := 3389053, hi := 6778104, k := 1883013288065, N0 := 40725210994092398320167630726306033535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15349, 1), (13740149, 1), (8007640149014397424109, 1)], hprime := hprime_8613, heq := rfl },
  { C := 3380195, D := 1824768, P := 1887927239563, Q := 1748596012800, lo := 3389698, hi := 6779393, k := 1882635406015, N0 := 40724348324894544426403502867825521985, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (10489167028303701190183039310299, 1)], hprime := hprime_8614, heq := rfl },
  { C := 3380195, D := 1824768, P := 1887887247671, Q := 1748558972160, lo := 3390987, hi := 6781971, k := 1881879641915, N0 := 40722623013909598016735204757339865285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (48781, 1), (21608964173449, 1), (1602004859568811, 1)], hprime := hprime_8615, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797765519049, Q := 1665087889920, lo := 33993176, hi := 67986348, k := 178765242565, N0 := 36927475245932669973168099711900639035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1249, 1), (34377150478003, 1), (35663998747274147, 1)], hprime := hprime_8616, heq := rfl },
  { C := 3380195, D := 1824768, P := 1887627300373, Q := 1748318208000, lo := 3399394, hi := 6798785, k := 1876967175265, N0 := 40711409383357191134339889249632504735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1688219339969197227217080209397989, 1)], hprime := hprime_8617, heq := rfl },
  { C := 3380195, D := 1824768, P := 1887527320643, Q := 1748225606400, lo := 3402639, hi := 6805276, k := 1875077765015, N0 := 40707096859690763001317978151490938985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7691, 1), (689544652733, 1), (318300747106576813, 1)], hprime := hprime_8618, heq := rfl },
  { C := 3380195, D := 1824768, P := 1887407344967, Q := 1748114484480, lo := 3406542, hi := 6813081, k := 1872810472715, N0 := 40701922132809424398151218504950090485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (487, 1), (3465761648842062345694779464497, 1)], hprime := hprime_8619, heq := rfl },
  { C := 3380195, D := 1824768, P := 1887287369291, Q := 1748003362560, lo := 3410454, hi := 6820906, k := 1870543180415, N0 := 40696747734857222329303950136113638785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1663, 1), (9209, 1), (19531, 1), (5642131912054248604967, 1)], hprime := hprime_8620, heq := rfl },
  { C := 3380195, D := 1824768, P := 1887147397669, Q := 1747873720320, lo := 3415031, hi := 6830058, k := 1867898006065, N0 := 40690711352976200813191494070680835535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (2725946744344375768987353882911, 1)], hprime := hprime_8621, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797705531211, Q := 1665032328960, lo := 34208979, hi := 68417955, k := 177631596415, N0 := 36925010888283683818144478946836934785, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (4061551978586655544541432926867, 1)], hprime := hprime_8622, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886907446317, Q := 1747651476480, lo := 3422906, hi := 6845809, k := 1863363421465, N0 := 40680364311360524858534244147431381735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (7596497, 1), (9134925615437, 1), (24309676602401, 1)], hprime := hprime_8623, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886807466587, Q := 1747558874880, lo := 3426199, hi := 6852395, k := 1861474011215, N0 := 40676053432339779397109789437811799985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (907, 1), (265672263442217905880190819511, 1)], hprime := hprime_8624, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886727482803, Q := 1747484793600, lo := 3428838, hi := 6857673, k := 1859962483015, N0 := 40672604893587751295129971308968332985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (916931, 1), (2999801027, 1), (613176661211358347, 1)], hprime := hprime_8625, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886687490911, Q := 1747447752960, lo := 3430159, hi := 6860315, k := 1859206718915, N0 := 40670880679033259999859977457497332285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (5309, 1), (10954324127775343468865984119, 1)], hprime := hprime_8626, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886627503073, Q := 1747392192000, lo := 3432143, hi := 6864282, k := 1858073072765, N0 := 40668294425728426501604880696479247235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (8119779393883, 1), (12217308526464928499, 1)], hprime := hprime_8627, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886547519289, Q := 1747318110720, lo := 3434791, hi := 6869579, k := 1856561544565, N0 := 40664846215905534933944553845340177035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (26993, 1), (57169631, 1), (47510268871413800401, 1)], hprime := hprime_8628, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886487531451, Q := 1747262549760, lo := 3436781, hi := 6873558, k := 1855427898415, N0 := 40662260154476031080709160329649656785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (13723, 1), (255203353, 1), (661285577, 1), (5557871003, 1)], hprime := hprime_8629, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886427543613, Q := 1747206988800, lo := 3438772, hi := 6877542, k := 1854294252265, N0 := 40659674175278811361053639633385235735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (331, 1), (2207, 1), (226657, 1), (11327067093654803219, 1)], hprime := hprime_8630, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886387551721, Q := 1747169948160, lo := 3440102, hi := 6880200, k := 1853538488165, N0 := 40657950234831933844383221846667899035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (2039, 1), (118125306369786479616737624633, 1)], hprime := hprime_8631, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797645543373, Q := 1664976768000, lo := 34427554, hi := 68855105, k := 176497950265, N0 := 36922546612866981796700731001199329735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (991511, 1), (220601674390757987700271357, 1)], hprime := hprime_8632, heq := rfl },
  { C := 3380195, D := 1824768, P := 1886147600369, Q := 1746947704320, lo := 3448100, hi := 6896196, k := 1849003903565, N0 := 40647607359651987324439528107674138035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1393933, 1), (8008088675462608974286723, 1)], hprime := hprime_8633, heq := rfl },
  { C := 3380195, D := 1824768, P := 1885947640909, Q := 1746762501120, lo := 3454795, hi := 6909586, k := 1845225083065, N0 := 40638989302063282412684895562609438535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (499, 1), (4129, 1), (6983, 1), (362631594274832110931, 1)], hprime := hprime_8634, heq := rfl },
  { C := 3380195, D := 1824768, P := 1885827665233, Q := 1746651379200, lo := 3458825, hi := 6917646, k := 1842957790765, N0 := 40633818906082241511391437739176481235, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (439, 1), (42178823517382798576573517861, 1)], hprime := hprime_8635, heq := rfl },
  { C := 3380195, D := 1824768, P := 1885707689557, Q := 1746540257280, lo := 3462865, hi := 6925727, k := 1840690498465, N0 := 40628648839030337144417471193447920735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (75403, 1), (7952591, 1), (90632956448232579103, 1)], hprime := hprime_8636, heq := rfl },
  { C := 3380195, D := 1824768, P := 1885647701719, Q := 1746484696320, lo := 3464889, hi := 6929774, k := 1839556852315, N0 := 40626063928852811161300297149722789285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (32497, 1), (15736965451, 1), (22108890622183153, 1)], hprime := hprime_8637, heq := rfl },
  { C := 3380195, D := 1824768, P := 1885407750367, Q := 1746262452480, lo := 3473009, hi := 6946015, k := 1835022267715, N0 := 40615725110465548564630329169083255485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5527, 1), (9539, 1), (4563694783592060413092709, 1)], hprime := hprime_8638, heq := rfl },
  { C := 3380195, D := 1824768, P := 1885247782799, Q := 1746114289920, lo := 3478445, hi := 6956886, k := 1831999211315, N0 := 40608833295827676909782553354666670285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (939971, 1), (597089858567, 1), (8357659001093, 1)], hprime := hprime_8639, heq := rfl },
  { C := 3380195, D := 1824768, P := 1884947843609, Q := 1745836485120, lo := 3488685, hi := 6977368, k := 1826330980565, N0 := 40595912719500446783890536074969141035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (155797, 1), (96366444929, 1), (3866447500355017, 1)], hprime := hprime_8640, heq := rfl },
  { C := 3380195, D := 1824768, P := 1884887855771, Q := 1745780924160, lo := 3490741, hi := 6981479, k := 1825197334415, N0 := 40593328850931853159451751077307932785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1683322780465762104891219202874059, 1)], hprime := hprime_8641, heq := rfl },
  { C := 3380195, D := 1824768, P := 1884807871987, Q := 1745706842880, lo := 3493486, hi := 6986969, k := 1823685806215, N0 := 40589883820757281423546506577311364985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (53, 1), (12520289, 1), (22439611, 1), (7690656367803179, 1)], hprime := hprime_8642, heq := rfl },
  { C := 3380195, D := 1824768, P := 1884527928743, Q := 1745447558400, lo := 3503129, hi := 7006256, k := 1818395457515, N0 := 40577827366398258217996370299288766485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (263376290687941, 1), (491452438941157783, 1)], hprime := hprime_8643, heq := rfl },
  { C := 3380195, D := 1824768, P := 1884447944959, Q := 1745373477120, lo := 3505895, hi := 7011787, k := 1816883929315, N0 := 40574382994081959550730108354700992285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (19391, 1), (82703987, 1), (15658970374034412281, 1)], hprime := hprime_8644, heq := rfl },
  { C := 3380195, D := 1824768, P := 1884347965229, Q := 1745280875520, lo := 3509358, hi := 7018714, k := 1814994519065, N0 := 40570077734267296550596962972531522535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1871, 1), (109323420029, 1), (8224917994267781551, 1)], hprime := hprime_8645, heq := rfl },
  { C := 3380195, D := 1824768, P := 1884207993607, Q := 1745151233280, lo := 3514219, hi := 7028436, k := 1812349344715, N0 := 40564050754277427640449965928149394485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (93287797, 1), (156555602471, 1), (313830057091, 1)], hprime := hprime_8646, heq := rfl },
  { C := 3380195, D := 1824768, P := 1884048026039, Q := 1745003070720, lo := 3519792, hi := 7039581, k := 1809326288315, N0 := 40557163325361376443195407149791433285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (16020083, 1), (78953041511, 1), (69983084107897, 1)], hprime := hprime_8647, heq := rfl },
  { C := 3380195, D := 1824768, P := 1883988038201, Q := 1744947509760, lo := 3521887, hi := 7043770, k := 1808192642165, N0 := 40554580690277044822454714443521713035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (2397888933169, 1), (17105655808372891121, 1)], hprime := hprime_8648, heq := rfl },
  { C := 3380195, D := 1824768, P := 1883928050363, Q := 1744891948800, lo := 3523984, hi := 7047965, k := 1807058996015, N0 := 40551998137424997335293894556678091985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (203819323889341, 1), (8250487970200750279, 1)], hprime := hprime_8649, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797425587967, Q := 1664773044480, lo := 35253599, hi := 70507195, k := 172341247715, N0 := 36913511639881949749812567100062515485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (614997286253701644895638542951, 1)], hprime := hprime_8650, heq := rfl },
  { C := 3380195, D := 1824768, P := 1883788078741, Q := 1744762306560, lo := 3528888, hi := 7057772, k := 1804413821665, N0 := 40545972500562435940284820229588917535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (311, 1), (10131318571019, 1), (800033662094603, 1)], hprime := hprime_8651, heq := rfl },
  { C := 3380195, D := 1824768, P := 1883688099011, Q := 1744669704960, lo := 3532399, hi := 7064795, k := 1802524411415, N0 := 40541668748339648722449343203564599785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (470653, 1), (3572017050965583691119664303, 1)], hprime := hprime_8652, heq := rfl },
  { C := 3380195, D := 1824768, P := 1883628111173, Q := 1744614144000, lo := 3534510, hi := 7069016, k := 1801390765265, N0 := 40539086606649021903187887413851474735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1979, 1), (96765416887, 1), (8778508355637469193, 1)], hprime := hprime_8653, heq := rfl },
  { C := 3380195, D := 1824768, P := 1883508135497, Q := 1744503022080, lo := 3538738, hi := 7077474, k := 1799123472965, N0 := 40533922569964620665404594292703522235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2019084787, 1), (4645566641, 1), (179200045783667, 1)], hprime := hprime_8654, heq := rfl },
  { C := 3380195, D := 1824768, P := 1883308176037, Q := 1744317818880, lo := 3545810, hi := 7091618, k := 1795344652465, N0 := 40525316573110922012031308596800038735, pe := [(5, 1), (7, 5), (13, 1), (53, 1), (24799, 1), (28223626825008428158156811, 1)], hprime := hprime_8655, heq := rfl },
  { C := 3380195, D := 1824768, P := 1883208196307, Q := 1744225217280, lo := 3549357, hi := 7098712, k := 1793455242215, N0 := 40521013917318589908594135829790376985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (83, 1), (146677, 1), (7976598899, 1), (596674082918699, 1)], hprime := hprime_8656, heq := rfl },
  { C := 3380195, D := 1824768, P := 1883128212523, Q := 1744151136000, lo := 3552200, hi := 7104398, k := 1791943714015, N0 := 40517571957149292493004143255034845985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (11127028451459629148136521127389, 1)], hprime := hprime_8657, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882948249009, Q := 1743984453120, lo := 3558615, hi := 7117227, k := 1788542775565, N0 := 40509828081278220176195833288104546035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (109, 1), (27883, 1), (19059396250283807880157243, 1)], hprime := hprime_8658, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882848269279, Q := 1743891851520, lo := 3562189, hi := 7124375, k := 1786653365315, N0 := 40505526247808729408557388715355876285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (241, 1), (379, 1), (467, 1), (20357, 1), (2349209, 1), (13498596384551, 1)], hprime := hprime_8659, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882788281441, Q := 1743836290560, lo := 3564337, hi := 7128671, k := 1785519719165, N0 := 40502945257370080459414152397608140035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (344954405657977, 1), (4868976099834549817, 1)], hprime := hprime_8660, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882728293603, Q := 1743780729600, lo := 3566488, hi := 7132973, k := 1784386073015, N0 := 40500364349163715643850788899286502985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (397, 1), (601, 1), (535957, 1), (13133386877292261566491, 1)], hprime := hprime_8661, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882648309819, Q := 1743706648320, lo := 3569360, hi := 7138717, k := 1782874544815, N0 := 40496923266138782319779439731742696785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10280567824451, 1), (163349443885740967609, 1)], hprime := hprime_8662, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882608317927, Q := 1743669607680, lo := 3570798, hi := 7141593, k := 1782118780715, N0 := 40495202779447838413463680360921526485, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1777, 1), (4354809384298902851942499871, 1)], hprime := hprime_8663, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882528334143, Q := 1743595526400, lo := 3573677, hi := 7147351, k := 1780607252515, N0 := 40491761915708996112271992045180651485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2270941, 1), (10613063, 1), (3666732381909401407, 1)], hprime := hprime_8664, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882428354413, Q := 1743502924800, lo := 3577283, hi := 7154564, k := 1778717842265, N0 := 40487461041616153569732063699069805735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (383, 1), (2297, 1), (23293, 1), (1222850254622295508669, 1)], hprime := hprime_8665, heq := rfl },
  { C := 3380195, D := 1824768, P := 132215050789, Q := 122457424320, lo := 3577553, hi := 7155102, k := 124921391665, N0 := 199730975778285058810364712383337935, pe := [(5, 1), (7, 1), (23, 1), (113, 1), (2195690383974991027432141069459, 1)], hprime := hprime_8666, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882348370629, Q := 1743428843520, lo := 3580174, hi := 7160344, k := 1777206314065, N0 := 40484020506806447802859866661033327535, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (257, 1), (159323335462509390466983593357, 1)], hprime := hprime_8667, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882228394953, Q := 1743317721600, lo := 3584518, hi := 7169034, k := 1774939021765, N0 := 40478859978699502931151147168732274235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (476382727, 1), (3523587011089089871096607, 1)], hprime := hprime_8668, heq := rfl },
  { C := 3380195, D := 1824768, P := 1882108419277, Q := 1743206599680, lo := 3588874, hi := 7177746, k := 1772671729465, N0 := 40473699779521694593761918954135617735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2003, 1), (169957, 1), (4930212447411951752109859, 1)], hprime := hprime_8669, heq := rfl },
  { C := 3380195, D := 1824768, P := 1881588524681, Q := 1742725071360, lo := 3607879, hi := 7215756, k := 1762846796165, N0 := 40451342717376769528322718122134247035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3581, 1), (17627, 1), (1243559, 1), (21369607976656349873, 1)], hprime := hprime_8670, heq := rfl },
  { C := 3380195, D := 1824768, P := 1881508540897, Q := 1742650990080, lo := 3610822, hi := 7221641, k := 1761335267965, N0 := 40447903717569700921608147046718287235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1677292295980497653809170518213489, 1)], hprime := hprime_8671, heq := rfl },
  { C := 3380195, D := 1824768, P := 1881408561167, Q := 1742558388480, lo := 3614508, hi := 7229012, k := 1759445857715, N0 := 40443605173391575497164615251013585485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (129008772622821976418011819171003, 1)], hprime := hprime_8672, heq := rfl },
  { C := 3380195, D := 1824768, P := 1881328577383, Q := 1742484307200, lo := 3617462, hi := 7234920, k := 1757934329515, N0 := 40440166502513643424769535453302022485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (319411, 1), (5250199427726807309790828749, 1)], hprime := hprime_8673, heq := rfl },
  { C := 3380195, D := 1824768, P := 1881208601707, Q := 1742373185280, lo := 3621902, hi := 7243802, k := 1755667037215, N0 := 40435008770304359094776491821488341985, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (29021, 1), (68111, 1), (413889647, 1), (10096248806309, 1)], hprime := hprime_8674, heq := rfl },
  { C := 3380195, D := 1824768, P := 1881088626031, Q := 1742262063360, lo := 3626354, hi := 7252706, k := 1753399744915, N0 := 40429851367024211299102939467379058285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (7610333, 1), (42939313, 1), (76573998198191113, 1)], hprime := hprime_8675, heq := rfl },
  { C := 3380195, D := 1824768, P := 1881048634139, Q := 1742225022720, lo := 3627841, hi := 7255679, k := 1752643980815, N0 := 40428132305692859041504975633276940785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (197, 1), (587, 1), (30307, 1), (1080841, 1), (2470889, 1), (179115879167, 1)], hprime := hprime_8676, heq := rfl },
  { C := 3380195, D := 1824768, P := 1880988646301, Q := 1742169461760, lo := 3630073, hi := 7260144, k := 1751510334665, N0 := 40425553782222734099757923898312180535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (15400703, 1), (2053772320655005590733351, 1)], hprime := hprime_8677, heq := rfl },
  { C := 3380195, D := 1824768, P := 1880688707111, Q := 1741891656960, lo := 3641278, hi := 7282554, k := 1745842103915, N0 := 40412662398356371394720757514879867285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (170002818998699, 1), (92127714206030863, 1)], hprime := hprime_8678, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797125648777, Q := 1664495239680, lo := 36446424, hi := 72892844, k := 166673016965, N0 := 36901193003874577428589588019411130235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (63611, 1), (829512471387994202677776631, 1)], hprime := hprime_8679, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797065660939, Q := 1664439678720, lo := 36694791, hi := 73389579, k := 165539370815, N0 := 36898729523369955365084610661559150785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1529401, 1), (6475279, 1), (4984052375856899491, 1)], hprime := hprime_8680, heq := rfl },
  { C := 3380195, D := 1824768, P := 1879908865217, Q := 1741169364480, lo := 3670755, hi := 7341507, k := 1731104703965, N0 := 40379154421481071990469244790809459235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1674441402508027036718608533726289, 1)], hprime := hprime_8681, heq := rfl },
  { C := 3380195, D := 1824768, P := 1879828881433, Q := 1741095283200, lo := 3673807, hi := 7347610, k := 1729593175765, N0 := 40375718491679277704069925640634536235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (294979, 1), (320057, 1), (2047696457, 1), (509448242227, 1)], hprime := hprime_8682, heq := rfl },
  { C := 3380195, D := 1824768, P := 1879788889541, Q := 1741058242560, lo := 3675334, hi := 7350666, k := 1728837411665, N0 := 40374000581599903316590181278497807535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (778620187, 1), (2150249519861324279848207, 1)], hprime := hprime_8683, heq := rfl },
  { C := 3380195, D := 1824768, P := 1879728901703, Q := 1741002681600, lo := 3677629, hi := 7355254, k := 1727703765515, N0 := 40371423785007745180020458751481130485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (10093, 1), (4196259517, 1), (1363032431406394811, 1)], hprime := hprime_8684, heq := rfl },
  { C := 3380195, D := 1824768, P := 1879488950351, Q := 1740780437760, lo := 3686836, hi := 7373668, k := 1723169180915, N0 := 40361117420961953969540296837675414285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 1), (3229, 1), (66947, 1), (571400099, 1), (41950188453809, 1)], hprime := hprime_8685, heq := rfl },
  { C := 3380195, D := 1824768, P := 1879348978729, Q := 1740650795520, lo := 3692229, hi := 7384455, k := 1720524006565, N0 := 40355105982873786305989262664826035035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2179, 1), (15042257, 1), (865487087, 1), (58990272000269, 1)], hprime := hprime_8686, heq := rfl },
  { C := 3380195, D := 1824768, P := 1797005673101, Q := 1664384117760, lo := 36946584, hi := 73893164, k := 164405724665, N0 := 36896266125097617435159506123133270535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5043738818997343, 1), (303348996443268163, 1)], hprime := hprime_8687, heq := rfl },
  { C := 3380195, D := 1824768, P := 1879248998999, Q := 1740558193920, lo := 3696091, hi := 7392180, k := 1718634596315, N0 := 40350812372632708896338100034687285285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (89, 1), (157, 1), (17107136369019011692101452669, 1)], hprime := hprime_8688, heq := rfl },
  { C := 3380195, D := 1824768, P := 1879129023323, Q := 1740447072000, lo := 3700738, hi := 7401472, k := 1716367304015, N0 := 40345660341861791161216238549749815985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (349, 1), (43980244240511511531469168579, 1)], hprime := hprime_8689, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878929063863, Q := 1740261868800, lo := 3708509, hi := 7417014, k := 1712588483515, N0 := 40337074354863898345612005580863804485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11504625957824323, 1), (145393377748089293, 1)], hprime := hprime_8690, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878889071971, Q := 1740224828160, lo := 3710067, hi := 7420131, k := 1711832719415, N0 := 40335357267107365293930989412988067785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (2923903, 1), (120739391, 1), (5270198926239217, 1)], hprime := hprime_8691, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878829084133, Q := 1740169267200, lo := 3712407, hi := 7424811, k := 1710699073265, N0 := 40332781703999469161059359177362878735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (491, 1), (6948301, 1), (70034616301524348515597, 1)], hprime := hprime_8692, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878709108457, Q := 1740058145280, lo := 3717096, hi := 7434190, k := 1708431780965, N0 := 40327630824480529296055717164390798235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (1901, 1), (18329, 1), (7195679, 1), (18579256248411181, 1)], hprime := hprime_8693, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878689112511, Q := 1740039624960, lo := 3717879, hi := 7435755, k := 1708053898915, N0 := 40326772376539927592725060703116712285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (8568559012399, 1), (121748854336611947, 1)], hprime := hprime_8694, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878589132781, Q := 1739947023360, lo := 3721798, hi := 7443594, k := 1706164488665, N0 := 40322480273890725965371566429123114535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (109, 1), (419, 1), (983408287, 1), (610317400697204297, 1)], hprime := hprime_8695, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878449161159, Q := 1739817381120, lo := 3727300, hi := 7454596, k := 1703519314315, N0 := 40316471713932502977116080936187207285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (811, 1), (2061457556255054220368547490469, 1)], hprime := hprime_8696, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878389173321, Q := 1739761820160, lo := 3729663, hi := 7459322, k := 1702385668165, N0 := 40313896753861357157163518043020079035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (624014401, 1), (12982315223, 1), (206357734115983, 1)], hprime := hprime_8697, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878329185483, Q := 1739706259200, lo := 3732029, hi := 7464055, k := 1701252022015, N0 := 40311321876022495470790827969279049985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (15559, 1), (94447, 1), (996409515901, 1), (1141647574943, 1)], hprime := hprime_8698, heq := rfl },
  { C := 3380195, D := 1824768, P := 187899741361, Q := 174032517120, lo := 3732806, hi := 7465608, k := 170150310925, N0 := 403400090185604628164697893510335475, pe := [(5, 2), (7, 2), (43, 1), (59, 1), (30553, 1), (4248401710133113468778971, 1)], hprime := hprime_8699, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878229205753, Q := 1739613657600, lo := 3735979, hi := 7471956, k := 1699362611765, N0 := 40307030595696135179236061889546444235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (40283, 1), (567365987329, 1), (881110431794569, 1)], hprime := hprime_8700, heq := rfl },
  { C := 3380195, D := 1824768, P := 1878049242239, Q := 1739446974720, lo := 3743112, hi := 7486222, k := 1695961673315, N0 := 40299306866734675589496592682010448285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5879, 1), (284254173638870272589251915721, 1)], hprime := hprime_8701, heq := rfl },
  { C := 3380195, D := 1824768, P := 1877849282779, Q := 1739261771520, lo := 3751072, hi := 7502140, k := 1692182852815, N0 := 40290725813673830788684728878690388785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (55103, 1), (4331562056528887589512516579, 1)], hprime := hprime_8702, heq := rfl },
  { C := 3380195, D := 1824768, P := 1877549343589, Q := 1738983966720, lo := 3763078, hi := 7526152, k := 1686514622065, N0 := 40277855947255149703714283578420699535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61522469, 1), (27148467673222813485662161, 1)], hprime := hprime_8703, heq := rfl },
  { C := 3380195, D := 1824768, P := 1877489355751, Q := 1738928405760, lo := 3765488, hi := 7530974, k := 1685380975915, N0 := 40275282220668265887459812976645059285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (139615986857, 1), (11962340926812191189887, 1)], hprime := hprime_8704, heq := rfl },
  { C := 3380195, D := 1824768, P := 1796825709587, Q := 1664217434880, lo := 37723236, hi := 75446469, k := 161004786215, N0 := 36888876423674308446863429424412224985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (431, 1), (14049397, 1), (252623185040976306300377, 1)], hprime := hprime_8705, heq := rfl },
  { C := 3380195, D := 1824768, P := 1877249404399, Q := 1738706161920, lo := 3775164, hi := 7550326, k := 1680846391315, N0 := 40264988136643571958240658763803490285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (523389559211, 1), (245398498999412415313, 1)], hprime := hprime_8706, heq := rfl },
  { C := 3380195, D := 1824768, P := 1877129428723, Q := 1738595040000, lo := 3780022, hi := 7560041, k := 1678579099015, N0 := 40259841588024929795110318573939300985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (53854636838301592229585813372669, 1)], hprime := hprime_8707, heq := rfl },
  { C := 3380195, D := 1824768, P := 1796805713641, Q := 1664198914560, lo := 37811561, hi := 75623118, k := 160626904165, N0 := 36888055391422987522374905802013275035, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (7535333136157510353688025216203, 1)], hprime := hprime_8708, heq := rfl },
  { C := 3380195, D := 1824768, P := 1876829489533, Q := 1738317235200, lo := 3792224, hi := 7584444, k := 1672910868265, N0 := 40246976655543296724932242439235563735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (29, 1), (53, 1), (151, 1), (347, 1), (1249, 1), (2709467, 1), (4726819, 1), (3613871431, 1)], hprime := hprime_8709, heq := rfl },
  { C := 3380195, D := 1824768, P := 1876729509803, Q := 1738224633600, lo := 3796309, hi := 7592615, k := 1671021458015, N0 := 40242688801562108665872177168923757985, pe := [(5, 1), (7, 2), (13, 2), (53, 1), (2417, 1), (72244565666677, 1), (105021084043181, 1)], hprime := hprime_8710, heq := rfl },
  { C := 3380195, D := 1824768, P := 1876609534127, Q := 1738113511680, lo := 3801224, hi := 7602445, k := 1668754165715, N0 := 40237543678303058151459632515778621485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (115733, 1), (17638391, 1), (194557057, 1), (102470103149, 1)], hprime := hprime_8711, heq := rfl },
  { C := 3380195, D := 1824768, P := 1789147266323, Q := 1657105632000, lo := 380402353, hi := 760804703, k := 15898079015, N0 := 36574271931749967546551208347396640985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89003, 1), (251680579, 1), (67707078282062217347, 1)], hprime := hprime_8712, heq := rfl },
  { C := 3380195, D := 1824768, P := 1876489558451, Q := 1738002389760, lo := 3806152, hi := 7612302, k := 1666486873415, N0 := 40232398883973144171366579140337881785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (3467, 1), (5039, 1), (415709317, 1), (2032929231065483, 1)], hprime := hprime_8713, heq := rfl },
  { C := 3380195, D := 1824768, P := 1876309594937, Q := 1737835706880, lo := 3813570, hi := 7627137, k := 1663085934965, N0 := 40224682309220404203076045222872516235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (659, 1), (32713501, 1), (11053374307872807101753, 1)], hprime := hprime_8714, heq := rfl },
  { C := 3380195, D := 1824768, P := 1876229611153, Q := 1737761625600, lo := 3816877, hi := 7633750, k := 1661574406765, N0 := 40221252958001340603066551626785529235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (9675889, 1), (7379867617, 1), (139866081922759, 1)], hprime := hprime_8715, heq := rfl },
  { C := 3380195, D := 1824768, P := 1876129631423, Q := 1737669024000, lo := 3821018, hi := 7642033, k := 1659684996515, N0 := 40216966474558221437004366680242043485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23473, 1), (525773, 1), (135131053948488047584091, 1)], hprime := hprime_8716, heq := rfl },
  { C := 3380195, D := 1824768, P := 1876009655747, Q := 1737557902080, lo := 3826000, hi := 7651998, k := 1657417704215, N0 := 40211822995944853594189278415618890985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (307, 1), (1328358712841, 1), (31213427185445587, 1)], hprime := hprime_8717, heq := rfl },
  { C := 3380195, D := 1824768, P := 1875989659801, Q := 1737539381760, lo := 3826832, hi := 7653661, k := 1657039822165, N0 := 40210965781488513894556714245736293035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (45863, 1), (10784150303, 1), (116254787925740389, 1)], hprime := hprime_8718, heq := rfl },
  { C := 3380195, D := 1824768, P := 1875949667909, Q := 1737502341120, lo := 3828497, hi := 7656991, k := 1656284058065, N0 := 40209251379986595873151543512446463535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (479, 1), (1657, 1), (161598508118631820129301231, 1)], hprime := hprime_8719, heq := rfl },
  { C := 3380195, D := 1824768, P := 1875929671963, Q := 1737483820800, lo := 3829330, hi := 7658656, k := 1655906176015, N0 := 40208394192941017551378936949039231985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (491, 1), (857, 1), (17455861662756695048543011, 1)], hprime := hprime_8720, heq := rfl },
  { C := 3380195, D := 1824768, P := 1875589740881, Q := 1737168975360, lo := 3843547, hi := 7687090, k := 1649482181165, N0 := 40193823411115016352102463301359982035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1666756102472113470955938764311009, 1)], hprime := hprime_8721, heq := rfl },
  { C := 3380195, D := 1824768, P := 1875349789529, Q := 1736946731520, lo := 3853649, hi := 7707295, k := 1644947596565, N0 := 40183539743179646009667199549157645035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1459, 1), (1543, 1), (8917879796750952643592279, 1)], hprime := hprime_8722, heq := rfl },
  { C := 3380195, D := 1824768, P := 1875209817907, Q := 1736817089280, lo := 3859568, hi := 7719132, k := 1642302422215, N0 := 40177541544489223852475689303910236985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (1847908589, 1), (5742697710941664447643, 1)], hprime := hprime_8723, heq := rfl },
  { C := 3380195, D := 1824768, P := 1875089842231, Q := 1736705967360, lo := 3864656, hi := 7729309, k := 1640035129915, N0 := 40172400587665902772776700835020793285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (101833, 1), (3418693, 1), (165003774739283562559, 1)], hprime := hprime_8724, heq := rfl },
  { C := 3380195, D := 1824768, P := 1874929874663, Q := 1736557804800, lo := 3871463, hi := 7742922, k := 1637012073515, N0 := 40165546490235687053230591530708374485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (61, 1), (8387, 1), (171346932938616667034917883, 1)], hprime := hprime_8725, heq := rfl },
  { C := 3380195, D := 1824768, P := 1874749911149, Q := 1736391121920, lo := 3879150, hi := 7758297, k := 1633611135065, N0 := 40157836329601109504170137528478746535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22859497, 1), (28346027, 1), (2569947033736545311, 1)], hprime := hprime_8726, heq := rfl },
  { C := 3380195, D := 1824768, P := 1874689923311, Q := 1736335560960, lo := 3881720, hi := 7763436, k := 1632477488915, N0 := 40155266440520818588309731833254402285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3557, 1), (3851, 1), (13989433, 1), (8689559257832642689, 1)], hprime := hprime_8727, heq := rfl },
  { C := 3380195, D := 1824768, P := 1796565762289, Q := 1663976670720, lo := 38904815, hi := 77809627, k := 156092319565, N0 := 36878203717086932252871520101585402035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1207121, 1), (1266868936704440364229812529, 1)], hprime := hprime_8728, heq := rfl },
  { C := 3380195, D := 1824768, P := 1874389984121, Q := 1736057756160, lo := 3894621, hi := 7789240, k := 1626809258165, N0 := 40142418228603626012705795648524169035, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (53, 1), (67, 1), (431, 1), (2089, 1), (3863, 1), (17327, 1), (1865457654298993, 1)], hprime := hprime_8729, heq := rfl },
  { C := 3380195, D := 1824768, P := 1874329996283, Q := 1736002195200, lo := 3897213, hi := 7794422, k := 1625675612015, N0 := 40139848832917039898324626869856419985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2971, 1), (560255094748817529969533074609, 1)], hprime := hprime_8730, heq := rfl },
  { C := 3380195, D := 1824768, P := 1874310000337, Q := 1735983674880, lo := 3898077, hi := 7796151, k := 1625297729965, N0 := 40138992385962018778770875681284081235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (887, 1), (6258583, 1), (37929131, 1), (129591595337999, 1)], hprime := hprime_8731, heq := rfl },
  { C := 3380195, D := 1824768, P := 1874250012499, Q := 1735928113920, lo := 3900673, hi := 7801343, k := 1624164083815, N0 := 40136423099918478175829537328517797785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (52671323, 1), (2708790967, 1), (402257066717531, 1)], hprime := hprime_8732, heq := rfl },
  { C := 3380195, D := 1824768, P := 132165491827, Q := 122411520000, lo := 3904824, hi := 7809646, k := 114408553735, N0 := 199581266441485968720663088612246265, pe := [(5, 1), (7, 1), (23, 1), (247927039057746544994612532437573, 1)], hprime := hprime_8733, heq := rfl },
  { C := 3380195, D := 1824768, P := 1796525770397, Q := 1663939630080, lo := 39093230, hi := 78186457, k := 155336555465, N0 := 36876561899281142804634091315065799735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (263, 1), (830633359532133738687035253629, 1)], hprime := hprime_8734, heq := rfl },
  { C := 3380195, D := 1824768, P := 1874030057093, Q := 1735724390400, lo := 3910223, hi := 7820442, k := 1620007381265, N0 := 40127003087968371330116875267909162735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (4591, 1), (11691775631031321895082950309, 1)], hprime := hprime_8735, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873950073309, Q := 1735650309120, lo := 3913707, hi := 7827412, k := 1618495853065, N0 := 40123577903185037164820937856077868535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (9911997413, 1), (167861541403923541165993, 1)], hprime := hprime_8736, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873850093579, Q := 1735557707520, lo := 3918072, hi := 7836142, k := 1616606442815, N0 := 40119296627786579792150698139853998785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (32425421371573, 1), (199639876381001519, 1)], hprime := hprime_8737, heq := rfl },
  { C := 3380195, D := 1824768, P := 1796505774451, Q := 1663921109760, lo := 39188126, hi := 78376250, k := 154958673415, N0 := 36875741004083628769445355725043681785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (6047, 1), (48751, 1), (133447, 1), (222533, 1), (1172304647053, 1)], hprime := hprime_8738, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873790105741, Q := 1735502146560, lo := 3920696, hi := 7841390, k := 1615472796665, N0 := 40116727972190550879988384736021142535, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (557, 1), (3547, 1), (37853, 1), (30935789, 1), (5406406679711, 1)], hprime := hprime_8739, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873710121957, Q := 1735428065280, lo := 3924201, hi := 7848398, k := 1613961268465, N0 := 40113303225979398760451769027795710735, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (1604066628903468163956890471497, 1)], hprime := hprime_8740, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873550154389, Q := 1735279902720, lo := 3931229, hi := 7862455, k := 1610938212065, N0 := 40106454172129276567137859314950709535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2753, 1), (94547699, 1), (213982829, 1), (29860075471043, 1)], hprime := hprime_8741, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873490166551, Q := 1735224341760, lo := 3933872, hi := 7867740, k := 1609804565915, N0 := 40103885927694668322874910008248349285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (386651, 1), (2337248027, 1), (1840243322195665567, 1)], hprime := hprime_8742, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873410182767, Q := 1735150260480, lo := 3937401, hi := 7874798, k := 1608293037715, N0 := 40100461729698743760537446429530245485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (31, 1), (53, 1), (12919, 1), (218533445946775998446493629, 1)], hprime := hprime_8743, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873350194929, Q := 1735094699520, lo := 3940052, hi := 7880101, k := 1607159391565, N0 := 40097893677139465161294200368155450035, pe := [(5, 1), (7, 1), (13, 2), (29, 1), (53, 1), (2683, 1), (838602923, 1), (1960270024643098913, 1)], hprime := hprime_8744, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873290207091, Q := 1735039138560, lo := 3942707, hi := 7885411, k := 1606025745415, N0 := 40095325706812470695630827126206753785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1662671603019385058910670832519459, 1)], hprime := hprime_8745, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873230219253, Q := 1734983577600, lo := 3945365, hi := 7890728, k := 1604892099265, N0 := 40092757818717760363547326703684156735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (238331, 1), (996552284681623090658814217, 1)], hprime := hprime_8746, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873110243577, Q := 1734872455680, lo := 3950694, hi := 7901385, k := 1602624806965, N0 := 40087622289225192100119944316917260235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (219979, 1), (7556867509902403130002266491, 1)], hprime := hprime_8747, heq := rfl },
  { C := 3380195, D := 1824768, P := 1873010263847, Q := 1734779854080, lo := 3955146, hi := 7910289, k := 1600735396715, N0 := 40083342932580031177646737053969038485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (1014611021, 1), (1907145944782353833801, 1)], hprime := hprime_8748, heq := rfl },
  { C := 3380195, D := 1824768, P := 1872990267901, Q := 1734761333760, lo := 3956038, hi := 7912072, k := 1600357514665, N0 := 40082487088661760371012053207854760535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2657, 1), (625569895234652742008962249837, 1)], hprime := hprime_8749, heq := rfl },
  { C := 3380195, D := 1824768, P := 1872650336819, Q := 1734446488320, lo := 3971261, hi := 7942519, k := 1593933519815, N0 := 40067939139999986929080265754155721785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (857, 1), (171268589, 1), (595796018315364806557, 1)], hprime := hprime_8750, heq := rfl },
  { C := 3380195, D := 1824768, P := 1872390389521, Q := 1734205724160, lo := 3982985, hi := 7965967, k := 1589021053165, N0 := 40056816019781649740264966828108214035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (227, 1), (15602365935837465196704777343, 1)], hprime := hprime_8751, heq := rfl },
  { C := 3380195, D := 1824768, P := 1872350397629, Q := 1734168683520, lo := 3984795, hi := 7969587, k := 1588265289065, N0 := 40055104907571097062054708871862352535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (383, 1), (3463, 1), (103511, 1), (229190089, 1), (3105189313547, 1)], hprime := hprime_8752, heq := rfl },
  { C := 3380195, D := 1824768, P := 1796345806883, Q := 1663772947200, lo := 39964292, hi := 79928581, k := 151935617015, N0 := 36869174171432653022254962282571134985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1528889660851447357340035757104339, 1)], hprime := hprime_8753, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871990470601, Q := 1733835317760, lo := 4001164, hi := 8002326, k := 1581463412165, N0 := 40039706542321805629759843654171583035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (222619, 1), (7027873, 1), (1061249471967522002107, 1)], hprime := hprime_8754, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871850498979, Q := 1733705675520, lo := 4007568, hi := 8015134, k := 1578818237815, N0 := 40033719088649843593671715147267803785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (2029, 1), (5701, 1), (24851, 1), (134305333074308563747, 1)], hprime := hprime_8755, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871810507087, Q := 1733668634880, lo := 4009402, hi := 8018801, k := 1578062473715, N0 := 40032008469832995716940694107578537485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (147607, 1), (11246390523412457099793380377, 1)], hprime := hprime_8756, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871790511141, Q := 1733650114560, lo := 4010320, hi := 8020636, k := 1577684591665, N0 := 40031153174129952467505162390971587535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (654439, 1), (2973284593, 1), (65623868701464959, 1)], hprime := hprime_8757, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871730523303, Q := 1733594553600, lo := 4013075, hi := 8026146, k := 1576550945515, N0 := 40028587341842345474918482454101470485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (947, 1), (40531, 1), (43245975638815979504205727, 1)], hprime := hprime_8758, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871550559789, Q := 1733427870720, lo := 4021364, hi := 8042724, k := 1573150007065, N0 := 40020890338373229298637679560047714535, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (1749047, 1), (624655007863818543727813, 1)], hprime := hprime_8759, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871510567897, Q := 1733390830080, lo := 4023210, hi := 8046418, k := 1572394242965, N0 := 40019179993663995200506234585112112235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (649760317, 1), (134423170461727311286543, 1)], hprime := hprime_8760, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871430584113, Q := 1733316748800, lo := 4026910, hi := 8053816, k := 1570882714765, N0 := 40015759413888572515683175061142373235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5839, 1), (284187729181361150763279203951, 1)], hprime := hprime_8761, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871390592221, Q := 1733279708160, lo := 4028762, hi := 8057521, k := 1570126950665, N0 := 40014049178822383928991560512108236535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (233064688499, 1), (31363382838936882133, 1)], hprime := hprime_8762, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871330604383, Q := 1733224147200, lo := 4031543, hi := 8063084, k := 1568993304515, N0 := 40011483894750004493604032704745447485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (309521, 1), (315324961056089747025798127, 1)], hprime := hprime_8763, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871250620599, Q := 1733150065920, lo := 4035259, hi := 8070514, k := 1567481776315, N0 := 40008063643903718343100464458480105285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1500127, 1), (27888611419, 1), (39655675052942843, 1)], hprime := hprime_8764, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871030665193, Q := 1732946342400, lo := 4045512, hi := 8091022, k := 1563325073765, N0 := 39998658707872369320364485959322990235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (349, 1), (701, 1), (4682811097, 1), (49924081128446797, 1)], hprime := hprime_8765, heq := rfl },
  { C := 3380195, D := 1824768, P := 1871010669247, Q := 1732927822080, lo := 4046447, hi := 8092891, k := 1562947191715, N0 := 39997803768509223983108403126895803485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (193, 1), (230859272576903, 1), (2863524445202557, 1)], hprime := hprime_8766, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870950681409, Q := 1732872261120, lo := 4049254, hi := 8098506, k := 1561813545565, N0 := 39995239005241310727060069842564976035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (963709896649, 1), (15229872506412599257, 1)], hprime := hprime_8767, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870910689517, Q := 1732835220480, lo := 4051128, hi := 8102254, k := 1561057781465, N0 := 39993529208747304186127776997136701735, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (14057, 1), (44207, 1), (116035516367493850436957, 1)], hprime := hprime_8768, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870890693571, Q := 1732816700160, lo := 4052066, hi := 8104129, k := 1560679899415, N0 := 39992674324205681604591609377660247785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (43571701, 1), (106021566547231374141601, 1)], hprime := hprime_8769, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870850701679, Q := 1732779659520, lo := 4053942, hi := 8107882, k := 1559924135315, N0 := 39990964582533197819379231745182706285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (431, 1), (9221, 1), (482852702621, 1), (123454411744247, 1)], hprime := hprime_8770, heq := rfl },
  { C := 3380195, D := 1824768, P := 1796225831207, Q := 1663661825280, lo := 40566992, hi := 81133982, k := 149668324715, N0 := 36864249430695080501901573691371854485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (52713291098965560856959216529091, 1)], hprime := hprime_8771, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870730726003, Q := 1732668537600, lo := 4059583, hi := 8119163, k := 1557656843015, N0 := 39985835576801837486621759699553012985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1559, 1), (121727, 1), (1142393807, 1), (7648390184153189, 1)], hprime := hprime_8772, heq := rfl },
  { C := 3380195, D := 1824768, P := 1796205835261, Q := 1663643304960, lo := 40669222, hi := 81338442, k := 149290442665, N0 := 36863428672551373356012626133726568535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 2), (307, 1), (5526437894555115586292135987, 1)], hprime := hprime_8773, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870530766543, Q := 1732483334400, lo := 4069020, hi := 8138037, k := 1553878022515, N0 := 39977287964869873674958175796179961485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1553, 1), (3823, 1), (168617, 1), (19205489, 1), (86223089643337, 1)], hprime := hprime_8774, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870430786813, Q := 1732390732800, lo := 4073756, hi := 8147509, k := 1551988612265, N0 := 39973014501538408992375853925435515735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (14827, 1), (5724160051373, 1), (2790079247615237, 1)], hprime := hprime_8775, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870350803029, Q := 1732316651520, lo := 4077553, hi := 8155103, k := 1550477084065, N0 := 39969595895337805513469742067692157535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (277, 1), (1217, 1), (117925449491, 1), (468462246728899, 1)], hprime := hprime_8776, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870310811137, Q := 1732279610880, lo := 4079454, hi := 8158906, k := 1549721319965, N0 := 39967886647059026529736601351771211235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (39799, 1), (81869, 1), (785092501, 1), (1229421570697, 1)], hprime := hprime_8777, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870290815191, Q := 1732261090560, lo := 4080406, hi := 8160809, k := 1549343437915, N0 := 39967032036625017726800009797048421285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (487, 1), (78467, 1), (6195845540008294513250653, 1)], hprime := hprime_8778, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870110851677, Q := 1732094407680, lo := 4088989, hi := 8177975, k := 1545942499465, N0 := 39959340953880359168270049901673807735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (206830469, 1), (18385942339, 1), (435743221686979, 1)], hprime := hprime_8779, heq := rfl },
  { C := 3380195, D := 1824768, P := 1870050863839, Q := 1732038846720, lo := 4091858, hi := 8183714, k := 1544808853315, N0 := 39956777424096707915919808908734468285, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (61, 1), (74217171954743, 1), (8926579865048213, 1)], hprime := hprime_8780, heq := rfl },
  { C := 3380195, D := 1824768, P := 1796145847423, Q := 1663587744000, lo := 40979041, hi := 81958079, k := 148156796515, N0 := 36860966452941774674065698673741443485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (367, 1), (499, 1), (3761, 1), (33029, 1), (328813, 1), (430081, 1), (36548663, 1)], hprime := hprime_8781, heq := rfl },
  { C := 3380195, D := 1824768, P := 1869890896271, Q := 1731890684160, lo := 4099531, hi := 8199058, k := 1541785796915, N0 := 39949941746698138118265211155868270285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (261697, 1), (466194026317, 1), (39132172651553, 1)], hprime := hprime_8782, heq := rfl },
  { C := 3380195, D := 1824768, P := 187807166231, Q := 173946769920, lo := 4104953, hi := 8209903, k := 154648562075, N0 := 403002681062190928409744230753908325, pe := [(5, 2), (7, 1), (23, 1), (4639, 1), (147673, 1), (1397512283, 1), (104582964167953, 1)], hprime := hprime_8783, heq := rfl },
  { C := 3380195, D := 1824768, P := 1869710932757, Q := 1731724001280, lo := 4108198, hi := 8216393, k := 1538384858465, N0 := 39942252308599162231332707649015640735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (113, 1), (1618977663967, 1), (10394601129259229, 1)], hprime := hprime_8784, heq := rfl },
  { C := 3380195, D := 1824768, P := 1869650944919, Q := 1731668440320, lo := 4111096, hi := 8222189, k := 1537251212315, N0 := 39939689327030738536181618785583629285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (411919, 1), (671603, 1), (337410761, 1), (28664434993, 1)], hprime := hprime_8785, heq := rfl },
  { C := 3380195, D := 1824768, P := 1869211034107, Q := 1731260993280, lo := 4132477, hi := 8264951, k := 1528937807215, N0 := 39920896641515424408903081047324131985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (79379, 1), (2701987, 1), (4414961, 1), (1748224775724563, 1)], hprime := hprime_8786, heq := rfl },
  { C := 3380195, D := 1824768, P := 1869091058431, Q := 1731149871360, lo := 4138348, hi := 8276694, k := 1526670514915, N0 := 39915772131148930045178656463654528285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (1019, 1), (29283228629, 1), (210915442123083343, 1)], hprime := hprime_8787, heq := rfl },
  { C := 3380195, D := 1824768, P := 1868791119241, Q := 1730872066560, lo := 4153104, hi := 8306205, k := 1521002284165, N0 := 39902962294297666473515369344437255035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1654694683570295105681748676941209, 1)], hprime := hprime_8788, heq := rfl },
  { C := 3380195, D := 1824768, P := 1868511175997, Q := 1730612782080, lo := 4166975, hi := 8333948, k := 1515711935465, N0 := 39891008301364673708486766071334259735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8093, 1), (204398736661044128891982999473, 1)], hprime := hprime_8789, heq := rfl },
  { C := 3380195, D := 1824768, P := 1868451188159, Q := 1730557221120, lo := 4169960, hi := 8339918, k := 1514578289315, N0 := 39888446964441932684933133596424232285, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (31, 1), (53, 1), (5659, 1), (11491, 1), (93904253, 1), (301312666476313, 1)], hprime := hprime_8790, heq := rfl },
  { C := 3380195, D := 1824768, P := 1868391200321, Q := 1730501660160, lo := 4172950, hi := 8345897, k := 1513444643165, N0 := 39885885709751475794959373940940304035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (6863014740012453431553228942049, 1)], hprime := hprime_8791, heq := rfl },
  { C := 3380195, D := 1824768, P := 1868331212483, Q := 1730446099200, lo := 4175944, hi := 8351885, k := 1512310997015, N0 := 39883324537293303038565487104882474985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (340447627915859, 1), (693994028582422103, 1)], hprime := hprime_8792, heq := rfl },
  { C := 3380195, D := 1824768, P := 1868311216537, Q := 1730427578880, lo := 4176943, hi := 8353883, k := 1511933114965, N0 := 39882470831414419705007496563846776235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (40085966353231, 1), (41257454783822019719, 1)], hprime := hprime_8793, heq := rfl },
  { C := 3380195, D := 1824768, P := 1868211236807, Q := 1730334977280, lo := 4181946, hi := 8363888, k := 1510043704715, N0 := 39878202439073809926517331891045114485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (70139155270427, 1), (386507513986023737, 1)], hprime := hprime_8794, heq := rfl },
  { C := 3380195, D := 1824768, P := 1868031273293, Q := 1730168294400, lo := 4190982, hi := 8381960, k := 1506642766265, N0 := 39870519908486701260294145215984817735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (158898072863, 1), (68907906420383203253, 1)], hprime := hprime_8795, heq := rfl },
  { C := 3380195, D := 1824768, P := 1795965883909, Q := 1663421061120, lo := 41937613, hi := 83875222, k := 144755858065, N0 := 36853580287506683429704153210342663535, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (53, 1), (7528290710359879319987488769503, 1)], hprime := hprime_8796, heq := rfl },
  { C := 3380195, D := 1824768, P := 1867611358427, Q := 1729779367680, lo := 4212225, hi := 8424448, k := 1498707243215, N0 := 39852596881913392381068924987424263985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (73259, 1), (369809904710897943337847861, 1)], hprime := hprime_8797, heq := rfl },
  { C := 3380195, D := 1824768, P := 1867551370589, Q := 1729723806720, lo := 4215279, hi := 8430554, k := 1497573597065, N0 := 39850036778474913361213384803905724535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (43, 1), (53, 1), (229, 1), (21023, 1), (20738791, 1), (70602563, 1), (187992677, 1)], hprime := hprime_8798, heq := rfl },
  { C := 3380195, D := 1824768, P := 1867351411129, Q := 1729538603520, lo := 4225490, hi := 8450976, k := 1493794776565, N0 := 39841503694246479815327332332476865035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (92861, 1), (1215583, 1), (2090896043836492242949, 1)], hprime := hprime_8799, heq := rfl }]
