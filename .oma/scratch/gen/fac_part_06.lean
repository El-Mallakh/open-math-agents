-- fac_part_06.lean (t387): gap-table entries 2400..2799 (400 entries).
-- hprime_2400.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_2400 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (19, 1), (29, 1), (67, 1), (12919, 1), (72796852808196326585609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP67
  · exact FacP1.primeP12919
  · exact FacP24.primeP72796852808196326585609

private theorem hprime_2401 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (683, 1), (3511, 1), (9209, 1), (254705677789, 1), (103113706721731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP683
  · exact FacP0.primeP3511
  · exact FacP0.primeP9209
  · exact FacP15.primeP254705677789
  · exact FacP17.primeP103113706721731

private theorem hprime_2402 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (842449, 1), (2301287, 1), (2984759719, 1), (68651045535637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP5.primeP842449
  · exact FacP6.primeP2301287
  · exact FacP12.primeP2984759719
  · exact FacP17.primeP68651045535637

private theorem hprime_2403 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1682574217, 1), (174499263215358094084298869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP1682574217
  · exact FacP26.primeP174499263215358094084298869

private theorem hprime_2404 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (20165941324351186405446693986213179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP20165941324351186405446693986213179

private theorem hprime_2405 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (139, 1), (197, 1), (331, 1), (14766352661, 1), (181502227299592489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP139
  · exact FacP0.primeP197
  · exact FacP0.primeP331
  · exact FacP13.primeP14766352661
  · exact FacP20.primeP181502227299592489

private theorem hprime_2406 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (457, 1), (73771, 1), (94141734047, 1), (14954681323955719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP457
  · exact FacP3.primeP73771
  · exact FacP14.primeP94141734047
  · exact FacP19.primeP14954681323955719

private theorem hprime_2407 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1571, 1), (502507, 1), (90127003, 1), (8499894584695584767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1571
  · exact FacP5.primeP502507
  · exact FacP9.primeP90127003
  · exact FacP22.primeP8499894584695584767

private theorem hprime_2408 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (21649, 1), (225149, 1), (391739255091075330158097281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP21649
  · exact FacP4.primeP225149
  · exact FacP27.primeP391739255091075330158097281

private theorem hprime_2409 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (66132019, 1), (1319124397, 1), (1224967654982460019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP66132019
  · exact FacP11.primeP1319124397
  · exact FacP21.primeP1224967654982460019

private theorem hprime_2410 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (131, 1), (1549, 1), (18477061, 1), (3042667991911685115919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP1549
  · exact FacP8.primeP18477061
  · exact FacP24.primeP3042667991911685115919

private theorem hprime_2411 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (17, 1), (23, 1), (929, 1), (79907, 1), (942449, 1), (1023071366538573827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP929
  · exact FacP3.primeP79907
  · exact FacP5.primeP942449
  · exact FacP21.primeP1023071366538573827

private theorem hprime_2412 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (2963, 1), (812372580709, 1), (25725539872283265691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP0.primeP2963
  · exact FacP15.primeP812372580709
  · exact FacP22.primeP25725539872283265691

private theorem hprime_2413 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (67, 1), (307, 1), (69203, 1), (16985971889139668550095509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP307
  · exact FacP3.primeP69203
  · exact FacP26.primeP16985971889139668550095509

private theorem hprime_2414 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (134707426751, 1), (8393296481341546507108603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP134707426751
  · exact FacP26.primeP8393296481341546507108603

private theorem hprime_2415 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (131, 1), (950510931551295712616335183429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP28.primeP950510931551295712616335183429

private theorem hprime_2416 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (5101, 1), (6779, 1), (17370726249231225190993199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP5101
  · exact FacP0.primeP6779
  · exact FacP26.primeP17370726249231225190993199

private theorem hprime_2417 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (604391202441678823472385147814683173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP604391202441678823472385147814683173

private theorem hprime_2418 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (37, 1), (593, 1), (37048397, 1), (754933193956724526719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP593
  · exact FacP9.primeP37048397
  · exact FacP23.primeP754933193956724526719

private theorem hprime_2419 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191, 1), (86767, 1), (659073361577, 1), (617747494152717101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP191
  · exact FacP3.primeP86767
  · exact FacP15.primeP659073361577
  · exact FacP21.primeP617747494152717101

private theorem hprime_2420 : ∀ q e, (q, e) ∈ [(5, 2), (13, 1), (17, 1), (23, 1), (137257857979536248463521774533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP28.primeP137257857979536248463521774533

private theorem hprime_2421 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1049, 1), (28387, 1), (48731, 1), (376133, 1), (1106728928109238373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1049
  · exact FacP1.primeP28387
  · exact FacP2.primeP48731
  · exact FacP4.primeP376133
  · exact FacP21.primeP1106728928109238373

private theorem hprime_2422 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (313, 1), (4431467927, 1), (418079153228335294674997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP313
  · exact FacP12.primeP4431467927
  · exact FacP25.primeP418079153228335294674997

private theorem hprime_2423 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (79, 1), (331, 1), (391524654932499123898676177893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP79
  · exact FacP0.primeP331
  · exact FacP28.primeP391524654932499123898676177893

private theorem hprime_2424 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (19, 1), (107, 1), (50723, 1), (643633, 1), (8125901543872056473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP107
  · exact FacP2.primeP50723
  · exact FacP5.primeP643633
  · exact FacP22.primeP8125901543872056473

private theorem hprime_2425 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (241, 1), (1291, 1), (20973149880583248354826119101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP241
  · exact FacP0.primeP1291
  · exact FacP27.primeP20973149880583248354826119101

private theorem hprime_2426 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (593, 1), (36269, 1), (101167252847, 1), (277546139560158901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP593
  · exact FacP2.primeP36269
  · exact FacP14.primeP101167252847
  · exact FacP21.primeP277546139560158901

private theorem hprime_2427 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (1187, 1), (1461752341490232313894812860713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP1187
  · exact FacP28.primeP1461752341490232313894812860713

private theorem hprime_2428 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (47, 1), (1321, 1), (39103, 1), (66134633, 1), (197919288335783107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP1321
  · exact FacP2.primeP39103
  · exact FacP9.primeP66134633
  · exact FacP20.primeP197919288335783107

private theorem hprime_2429 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (67, 1), (733, 1), (42419253721622301231070903187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP67
  · exact FacP0.primeP733
  · exact FacP28.primeP42419253721622301231070903187

private theorem hprime_2430 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (40767507113, 1), (14808697557047598939698759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP40767507113
  · exact FacP26.primeP14808697557047598939698759

private theorem hprime_2431 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (677, 1), (37121380381, 1), (143841750623911544807, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP677
  · exact FacP13.primeP37121380381
  · exact FacP23.primeP143841750623911544807

private theorem hprime_2432 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (1550900509250499505304738133890443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP30.primeP1550900509250499505304738133890443

private theorem hprime_2433 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1297, 1), (1997, 1), (6062047494121, 1), (7689059691723853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1297
  · exact FacP0.primeP1997
  · exact FacP16.primeP6062047494121
  · exact FacP19.primeP7689059691723853

private theorem hprime_2434 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (163, 1), (16069, 1), (937228988359, 1), (45339140269234241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP163
  · exact FacP1.primeP16069
  · exact FacP15.primeP937228988359
  · exact FacP20.primeP45339140269234241

private theorem hprime_2435 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (101, 2), (5903, 1), (876097983233310941534599093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP5903
  · exact FacP27.primeP876097983233310941534599093

private theorem hprime_2436 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (7321, 1), (158761, 1), (341140899356231513183706241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP7321
  · exact FacP3.primeP158761
  · exact FacP27.primeP341140899356231513183706241

private theorem hprime_2437 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (151, 1), (28949, 1), (55147, 1), (594218126659, 1), (22527319095353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP151
  · exact FacP2.primeP28949
  · exact FacP2.primeP55147
  · exact FacP15.primeP594218126659
  · exact FacP17.primeP22527319095353

private theorem hprime_2438 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (5581, 1), (2085353, 1), (414693203612543443489219, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5581
  · exact FacP6.primeP2085353
  · exact FacP25.primeP414693203612543443489219

private theorem hprime_2439 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (83, 1), (769110290041, 1), (758804383762494347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP83
  · exact FacP15.primeP769110290041
  · exact FacP21.primeP758804383762494347

private theorem hprime_2440 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (137, 1), (25523, 1), (7266020001228327863348294777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP137
  · exact FacP1.primeP25523
  · exact FacP27.primeP7266020001228327863348294777

private theorem hprime_2441 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (342922367, 1), (20266733171, 1), (1846646983500601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP10.primeP342922367
  · exact FacP13.primeP20266733171
  · exact FacP19.primeP1846646983500601

private theorem hprime_2442 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (571, 1), (126943, 1), (6717401, 1), (325698235905726011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP571
  · exact FacP3.primeP126943
  · exact FacP7.primeP6717401
  · exact FacP21.primeP325698235905726011

private theorem hprime_2443 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (25653031, 1), (74362099270685096674064022781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP25653031
  · exact FacP28.primeP74362099270685096674064022781

private theorem hprime_2444 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (3575013429571699, 1), (11250878734187257453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP19.primeP3575013429571699
  · exact FacP22.primeP11250878734187257453

private theorem hprime_2445 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (2402443030442329637673966993491297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP30.primeP2402443030442329637673966993491297

private theorem hprime_2446 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (284278850706436887792189663097034723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP284278850706436887792189663097034723

private theorem hprime_2447 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (37951, 1), (27210869931734159151071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP2.primeP37951
  · exact FacP24.primeP27210869931734159151071

private theorem hprime_2448 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (602849813266972601177500876303148969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP602849813266972601177500876303148969

private theorem hprime_2449 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (13240609861, 1), (3368320421602056003897589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP13.primeP13240609861
  · exact FacP25.primeP3368320421602056003897589

private theorem hprime_2450 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (367, 1), (57575400154897, 1), (318806752726948289917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP367
  · exact FacP17.primeP57575400154897
  · exact FacP23.primeP318806752726948289917

private theorem hprime_2451 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (101, 1), (857, 1), (1013, 1), (43938028968980150818200661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP0.primeP857
  · exact FacP0.primeP1013
  · exact FacP26.primeP43938028968980150818200661

private theorem hprime_2452 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (29, 1), (613, 1), (52302246115719519001070851651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP613
  · exact FacP28.primeP52302246115719519001070851651

private theorem hprime_2453 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (173743, 1), (138758921986249312113064112147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP173743
  · exact FacP28.primeP138758921986249312113064112147

private theorem hprime_2454 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (586890272957649169, 1), (11476275352753882549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP586890272957649169
  · exact FacP22.primeP11476275352753882549

private theorem hprime_2455 : ∀ q e, (q, e) ∈ [(5, 3), (197, 1), (7092542957, 1), (357040053492694346347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP197
  · exact FacP12.primeP7092542957
  · exact FacP23.primeP357040053492694346347

private theorem hprime_2456 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (33863, 1), (180337, 1), (59528826737, 1), (18526613975845901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP33863
  · exact FacP4.primeP180337
  · exact FacP14.primeP59528826737
  · exact FacP20.primeP18526613975845901

private theorem hprime_2457 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (146323, 1), (277294732264604369622564245081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP3.primeP146323
  · exact FacP28.primeP277294732264604369622564245081

private theorem hprime_2458 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (19, 1), (37, 1), (22397, 1), (582340939, 1), (3725211923, 1), (11597457581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP37
  · exact FacP1.primeP22397
  · exact FacP11.primeP582340939
  · exact FacP12.primeP3725211923
  · exact FacP13.primeP11597457581

private theorem hprime_2459 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (97, 1), (26431, 1), (103703, 1), (186226061869, 1), (957354424951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP97
  · exact FacP1.primeP26431
  · exact FacP3.primeP103703
  · exact FacP14.primeP186226061869
  · exact FacP15.primeP957354424951

private theorem hprime_2460 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1637, 1), (368065427570534302940755884268769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1637
  · exact FacP29.primeP368065427570534302940755884268769

private theorem hprime_2461 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (27733, 1), (4896788119, 1), (152985660048601069873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP1.primeP27733
  · exact FacP12.primeP4896788119
  · exact FacP23.primeP152985660048601069873

private theorem hprime_2462 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (23, 2), (47, 1), (3303454849323554522381205731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP27.primeP3303454849323554522381205731

private theorem hprime_2463 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (2224801, 1), (343430393, 1), (37247856379736672041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP6.primeP2224801
  · exact FacP10.primeP343430393
  · exact FacP22.primeP37247856379736672041

private theorem hprime_2464 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (82009, 1), (82096902061890370758211469119127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP82009
  · exact FacP29.primeP82096902061890370758211469119127

private theorem hprime_2465 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (97, 1), (2857, 1), (3436866187, 1), (1173264325578550316159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP97
  · exact FacP0.primeP2857
  · exact FacP12.primeP3436866187
  · exact FacP23.primeP1173264325578550316159

private theorem hprime_2466 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (4717823312619641318782341154869569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP4717823312619641318782341154869569

private theorem hprime_2467 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (8861, 1), (124769, 1), (310223, 1), (301314847, 1), (1067829230089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP8861
  · exact FacP3.primeP124769
  · exact FacP4.primeP310223
  · exact FacP10.primeP301314847
  · exact FacP15.primeP1067829230089

private theorem hprime_2468 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (127, 1), (2851, 1), (82266119771161727025265346821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP127
  · exact FacP0.primeP2851
  · exact FacP28.primeP82266119771161727025265346821

private theorem hprime_2469 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (61, 1), (3137, 1), (4594691, 1), (81652321, 1), (1880034785074729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP61
  · exact FacP0.primeP3137
  · exact FacP7.primeP4594691
  · exact FacP9.primeP81652321
  · exact FacP19.primeP1880034785074729

private theorem hprime_2470 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (2574179, 1), (140535018086730209597761663, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP6.primeP2574179
  · exact FacP26.primeP140535018086730209597761663

private theorem hprime_2471 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (92100474856040666332357016807366551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP92100474856040666332357016807366551

private theorem hprime_2472 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (659, 1), (9403, 1), (18553, 1), (1991884759, 1), (3507233984621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP659
  · exact FacP0.primeP9403
  · exact FacP1.primeP18553
  · exact FacP12.primeP1991884759
  · exact FacP16.primeP3507233984621

private theorem hprime_2473 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (71, 1), (461, 1), (7836529, 1), (469317195890548048436093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP461
  · exact FacP7.primeP7836529
  · exact FacP25.primeP469317195890548048436093

private theorem hprime_2474 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (37, 1), (560879136842072119895909722163921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP37
  · exact FacP30.primeP560879136842072119895909722163921

private theorem hprime_2475 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (83, 1), (1693, 1), (68271552042196630709226947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP83
  · exact FacP0.primeP1693
  · exact FacP26.primeP68271552042196630709226947

private theorem hprime_2476 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (38713177, 1), (128132551, 1), (227647331421150568541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP38713177
  · exact FacP10.primeP128132551
  · exact FacP23.primeP227647331421150568541

private theorem hprime_2477 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6727427315145109614030960904125918067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP6727427315145109614030960904125918067

private theorem hprime_2478 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (446141, 1), (144499335557, 1), (1866565403025409267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP446141
  · exact FacP14.primeP144499335557
  · exact FacP21.primeP1866565403025409267

private theorem hprime_2479 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (701, 1), (574969, 1), (24598460403089301717831383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP701
  · exact FacP5.primeP574969
  · exact FacP26.primeP24598460403089301717831383

private theorem hprime_2480 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (61, 1), (1433, 1), (4671344299, 1), (10449482893, 1), (26716978499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP61
  · exact FacP0.primeP1433
  · exact FacP12.primeP4671344299
  · exact FacP13.primeP10449482893
  · exact FacP13.primeP26716978499

private theorem hprime_2481 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (284083, 1), (52033763, 1), (544595101, 1), (115428065759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP4.primeP284083
  · exact FacP9.primeP52033763
  · exact FacP11.primeP544595101
  · exact FacP14.primeP115428065759

private theorem hprime_2482 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (43, 1), (317, 1), (183504940820597820941642073749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP0.primeP317
  · exact FacP28.primeP183504940820597820941642073749

private theorem hprime_2483 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (507676274715387162407336319984171997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP507676274715387162407336319984171997

private theorem hprime_2484 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (39681308313991, 1), (223371728360770833033889, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP39681308313991
  · exact FacP25.primeP223371728360770833033889

private theorem hprime_2485 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (53343814934299463241349187922417457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP53343814934299463241349187922417457

private theorem hprime_2486 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (239, 1), (136908840180487662779224398213731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP239
  · exact FacP29.primeP136908840180487662779224398213731

private theorem hprime_2487 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (906758979439995841817567055068209607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP906758979439995841817567055068209607

private theorem hprime_2488 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (347, 1), (56750259776720267284542834235171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP0.primeP347
  · exact FacP29.primeP56750259776720267284542834235171

private theorem hprime_2489 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (14029, 1), (631719263425907388954164611915693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP14029
  · exact FacP30.primeP631719263425907388954164611915693

private theorem hprime_2490 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (178037, 1), (633857953, 1), (480726119452428930917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP178037
  · exact FacP11.primeP633857953
  · exact FacP23.primeP480726119452428930917

private theorem hprime_2491 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (251, 1), (4742506334264302949266282567333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP29.primeP4742506334264302949266282567333

private theorem hprime_2492 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (709, 1), (733484357, 1), (1743356570983511719923449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP709
  · exact FacP11.primeP733484357
  · exact FacP25.primeP1743356570983511719923449

private theorem hprime_2493 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (431, 1), (1783, 1), (28769252386902238844052209821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP431
  · exact FacP0.primeP1783
  · exact FacP28.primeP28769252386902238844052209821

private theorem hprime_2494 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (10906497347, 1), (83099976040094856672400951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP10906497347
  · exact FacP26.primeP83099976040094856672400951

private theorem hprime_2495 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (263, 1), (90244132653950089, 1), (163403124663926083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP263
  · exact FacP20.primeP90244132653950089
  · exact FacP20.primeP163403124663926083

private theorem hprime_2496 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (5416721, 1), (124123996817, 1), (424996856275146971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP7.primeP5416721
  · exact FacP14.primeP124123996817
  · exact FacP21.primeP424996856275146971

private theorem hprime_2497 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (367, 1), (282679, 1), (85376386951335687934224826873, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP367
  · exact FacP4.primeP282679
  · exact FacP28.primeP85376386951335687934224826873

private theorem hprime_2498 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (5011, 1), (143723767563791, 1), (1257846030471603487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5011
  · exact FacP18.primeP143723767563791
  · exact FacP21.primeP1257846030471603487

private theorem hprime_2499 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2399, 1), (310131507817, 1), (27175538395428150887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2399
  · exact FacP15.primeP310131507817
  · exact FacP22.primeP27175538395428150887

private theorem hprime_2500 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (905728803284050153975994668343180303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP905728803284050153975994668343180303

private theorem hprime_2501 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (99504793095644523427261143265435883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP30.primeP99504793095644523427261143265435883

private theorem hprime_2502 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1103, 1), (2687, 1), (2721156553, 1), (280369565632486543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1103
  · exact FacP0.primeP2687
  · exact FacP12.primeP2721156553
  · exact FacP21.primeP280369565632486543

private theorem hprime_2503 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53003, 1), (23889419, 1), (715193485751522316775969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP53003
  · exact FacP8.primeP23889419
  · exact FacP25.primeP715193485751522316775969

private theorem hprime_2504 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (16057, 1), (34403, 1), (304349, 1), (52664370661438266033269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP16057
  · exact FacP2.primeP34403
  · exact FacP4.primeP304349
  · exact FacP24.primeP52664370661438266033269

private theorem hprime_2505 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (71, 1), (199, 1), (1489084229, 1), (642244838146527465781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP71
  · exact FacP0.primeP199
  · exact FacP11.primeP1489084229
  · exact FacP23.primeP642244838146527465781

private theorem hprime_2506 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (6691, 1), (9521, 1), (136898470279, 1), (176431830246631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP6691
  · exact FacP1.primeP9521
  · exact FacP14.primeP136898470279
  · exact FacP18.primeP176431830246631

private theorem hprime_2507 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (23111821, 1), (495828101537721680636755727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP8.primeP23111821
  · exact FacP27.primeP495828101537721680636755727

private theorem hprime_2508 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (487, 1), (18179347148171847435284202537821809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP487
  · exact FacP30.primeP18179347148171847435284202537821809

private theorem hprime_2509 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (12375747143764352262076857263107709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP12375747143764352262076857263107709

private theorem hprime_2510 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (2347347883429, 1), (87708200651000908804667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP16.primeP2347347883429
  · exact FacP24.primeP87708200651000908804667

private theorem hprime_2511 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (97, 1), (341477, 1), (5465503, 1), (4999890108502744520789, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP4.primeP341477
  · exact FacP7.primeP5465503
  · exact FacP24.primeP4999890108502744520789

private theorem hprime_2512 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (277, 1), (439, 1), (3469, 1), (17453427209, 1), (72268494241457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP277
  · exact FacP0.primeP439
  · exact FacP0.primeP3469
  · exact FacP13.primeP17453427209
  · exact FacP17.primeP72268494241457

private theorem hprime_2513 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (1068631, 1), (2397049, 1), (2923379, 1), (1130880944667907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP6.primeP1068631
  · exact FacP6.primeP2397049
  · exact FacP7.primeP2923379
  · exact FacP19.primeP1130880944667907

private theorem hprime_2514 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (797, 1), (169531, 1), (393952550861600156374317463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP797
  · exact FacP4.primeP169531
  · exact FacP27.primeP393952550861600156374317463

private theorem hprime_2515 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (431, 1), (1385369, 1), (3056589091, 1), (47082925846320457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP0.primeP431
  · exact FacP6.primeP1385369
  · exact FacP12.primeP3056589091
  · exact FacP20.primeP47082925846320457

private theorem hprime_2516 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (227, 1), (4903, 1), (3843319687, 1), (211692610530973510801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP227
  · exact FacP0.primeP4903
  · exact FacP12.primeP3843319687
  · exact FacP23.primeP211692610530973510801

private theorem hprime_2517 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (547, 1), (10061, 1), (128413, 1), (4522272974514175416961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP0.primeP547
  · exact FacP1.primeP10061
  · exact FacP3.primeP128413
  · exact FacP24.primeP4522272974514175416961

private theorem hprime_2518 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (127, 1), (141850909, 1), (25001188517, 1), (417963319225013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP127
  · exact FacP10.primeP141850909
  · exact FacP13.primeP25001188517
  · exact FacP18.primeP417963319225013

private theorem hprime_2519 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (28577088072305393, 1), (218256530165465453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP20.primeP28577088072305393
  · exact FacP20.primeP218256530165465453

private theorem hprime_2520 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (37, 1), (2490397061057, 1), (516521160518150942093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP16.primeP2490397061057
  · exact FacP23.primeP516521160518150942093

private theorem hprime_2521 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8846882400486017455380964652337821473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8846882400486017455380964652337821473

private theorem hprime_2522 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2939, 1), (4460653, 1), (9055763, 1), (32638220360155681577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2939
  · exact FacP7.primeP4460653
  · exact FacP8.primeP9055763
  · exact FacP22.primeP32638220360155681577

private theorem hprime_2523 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2377, 1), (97501, 1), (3301582511, 1), (11560228952152016393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2377
  · exact FacP3.primeP97501
  · exact FacP12.primeP3301582511
  · exact FacP22.primeP11560228952152016393

private theorem hprime_2524 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (2143, 1), (4679, 1), (6221, 1), (222945396703905948275279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP2143
  · exact FacP0.primeP4679
  · exact FacP0.primeP6221
  · exact FacP25.primeP222945396703905948275279

private theorem hprime_2525 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (3617, 1), (369548467, 1), (99474393630315625937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP3617
  · exact FacP10.primeP369548467
  · exact FacP23.primeP99474393630315625937

private theorem hprime_2526 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43457, 1), (20795240884685451428063733519197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP43457
  · exact FacP29.primeP20795240884685451428063733519197

private theorem hprime_2527 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (173, 1), (695021791326852804808803730070551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP30.primeP695021791326852804808803730070551

private theorem hprime_2528 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4651, 1), (15259, 1), (928703, 1), (2844833, 1), (47162190351432337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4651
  · exact FacP1.primeP15259
  · exact FacP5.primeP928703
  · exact FacP6.primeP2844833
  · exact FacP20.primeP47162190351432337

private theorem hprime_2529 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (903613057775549938287732860192642467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP903613057775549938287732860192642467

private theorem hprime_2530 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (23, 1), (5119, 1), (18979, 1), (14803199, 1), (237976709, 1), (1201683839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP5119
  · exact FacP1.primeP18979
  · exact FacP8.primeP14803199
  · exact FacP10.primeP237976709
  · exact FacP11.primeP1201683839

private theorem hprime_2531 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (311, 1), (14561, 1), (1379468094553, 1), (28927309441410539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP1.primeP14561
  · exact FacP15.primeP1379468094553
  · exact FacP20.primeP28927309441410539

private theorem hprime_2532 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (521, 1), (41441471, 1), (3969059237443, 1), (45198954297139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP521
  · exact FacP9.primeP41441471
  · exact FacP16.primeP3969059237443
  · exact FacP17.primeP45198954297139

private theorem hprime_2533 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 2), (1367, 1), (13567, 1), (130987, 1), (3021694289, 1), (314769234019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1367
  · exact FacP1.primeP13567
  · exact FacP3.primeP130987
  · exact FacP12.primeP3021694289
  · exact FacP15.primeP314769234019

private theorem hprime_2534 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2393467, 1), (8587279518053322738395220341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP2393467
  · exact FacP27.primeP8587279518053322738395220341

private theorem hprime_2535 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (163, 1), (223, 1), (607, 1), (17383, 1), (1181839, 1), (1245525163, 1), (15660251207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP163
  · exact FacP0.primeP223
  · exact FacP0.primeP607
  · exact FacP1.primeP17383
  · exact FacP6.primeP1181839
  · exact FacP11.primeP1245525163
  · exact FacP13.primeP15660251207

private theorem hprime_2536 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (21211, 1), (7429762516886908911638844012103, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP21211
  · exact FacP29.primeP7429762516886908911638844012103

private theorem hprime_2537 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (53, 1), (1773460889, 1), (6487249319, 1), (31520218612667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP53
  · exact FacP11.primeP1773460889
  · exact FacP12.primeP6487249319
  · exact FacP17.primeP31520218612667

private theorem hprime_2538 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (10147819377311894436505482649963387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP30.primeP10147819377311894436505482649963387

private theorem hprime_2539 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (44563, 1), (2669183214983234857256032921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP2.primeP44563
  · exact FacP27.primeP2669183214983234857256032921

private theorem hprime_2540 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3019, 1), (10679419, 1), (509249592757, 1), (16445444697863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3019
  · exact FacP8.primeP10679419
  · exact FacP15.primeP509249592757
  · exact FacP17.primeP16445444697863

private theorem hprime_2541 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (2473, 1), (263288387, 1), (55480380637696011943853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2473
  · exact FacP10.primeP263288387
  · exact FacP24.primeP55480380637696011943853

private theorem hprime_2542 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (107, 1), (58197935721789208322727504229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP28.primeP58197935721789208322727504229

private theorem hprime_2543 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (583501, 1), (865182661599743, 1), (17508958027880927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP583501
  · exact FacP18.primeP865182661599743
  · exact FacP20.primeP17508958027880927

private theorem hprime_2544 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (29, 1), (67, 1), (2702317, 1), (40830739, 1), (17754143386391443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP67
  · exact FacP6.primeP2702317
  · exact FacP9.primeP40830739
  · exact FacP20.primeP17754143386391443

private theorem hprime_2545 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3091583683, 1), (14026442329063, 1), (20821430191073, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP3091583683
  · exact FacP17.primeP14026442329063
  · exact FacP17.primeP20821430191073

private theorem hprime_2546 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (19, 1), (29, 1), (43, 1), (73, 1), (463, 1), (27161497505016598301062669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP73
  · exact FacP0.primeP463
  · exact FacP26.primeP27161497505016598301062669

private theorem hprime_2547 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (83, 1), (1249, 1), (9931, 1), (223429, 1), (4162661, 1), (3819247661389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP1249
  · exact FacP1.primeP9931
  · exact FacP4.primeP223429
  · exact FacP7.primeP4162661
  · exact FacP16.primeP3819247661389

private theorem hprime_2548 : ∀ q e, (q, e) ∈ [(5, 1), (1933, 1), (4263827, 1), (20124466697083181007769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP1933
  · exact FacP7.primeP4263827
  · exact FacP24.primeP20124466697083181007769

private theorem hprime_2549 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (133213, 1), (1098397, 1), (7878021256663818868477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP3.primeP133213
  · exact FacP6.primeP1098397
  · exact FacP24.primeP7878021256663818868477

private theorem hprime_2550 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (6045010624334509, 1), (149339030816340449083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP6045010624334509
  · exact FacP23.primeP149339030816340449083

private theorem hprime_2551 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (1899252422843, 1), (125747227024169386481927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP16.primeP1899252422843
  · exact FacP25.primeP125747227024169386481927

private theorem hprime_2552 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (7681, 1), (6931540118880278848266996699313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP7681
  · exact FacP29.primeP6931540118880278848266996699313

private theorem hprime_2553 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (29, 1), (331, 1), (21317503765586635775019789979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP331
  · exact FacP27.primeP21317503765586635775019789979

private theorem hprime_2554 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (5639, 1), (299977, 1), (12408790307228100658602047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP5639
  · exact FacP4.primeP299977
  · exact FacP26.primeP12408790307228100658602047

private theorem hprime_2555 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1933, 1), (21089, 1), (216757353565478612671945622179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1933
  · exact FacP1.primeP21089
  · exact FacP28.primeP216757353565478612671945622179

private theorem hprime_2556 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (29, 1), (5923, 1), (237264438323798788521738012211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP0.primeP5923
  · exact FacP28.primeP237264438323798788521738012211

private theorem hprime_2557 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (1439, 1), (6091, 1), (16901, 1), (75577, 1), (34041493, 1), (2502241739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1439
  · exact FacP0.primeP6091
  · exact FacP1.primeP16901
  · exact FacP3.primeP75577
  · exact FacP9.primeP34041493
  · exact FacP12.primeP2502241739

private theorem hprime_2558 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (31638101544580969067563366800130927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP30.primeP31638101544580969067563366800130927

private theorem hprime_2559 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2189347111201150422650816734041605131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP2189347111201150422650816734041605131

private theorem hprime_2560 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (55609, 1), (294509531, 1), (5236899786903180160769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP2.primeP55609
  · exact FacP10.primeP294509531
  · exact FacP24.primeP5236899786903180160769

private theorem hprime_2561 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (319944009613, 1), (563999936277778345045187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP319944009613
  · exact FacP25.primeP563999936277778345045187

private theorem hprime_2562 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (9001, 1), (14362821775441397476790734634677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP9001
  · exact FacP29.primeP14362821775441397476790734634677

private theorem hprime_2563 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1333411, 1), (5694050651, 1), (165164266379469784783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1333411
  · exact FacP12.primeP5694050651
  · exact FacP23.primeP165164266379469784783

private theorem hprime_2564 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (21693933745142405621627089387663589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP30.primeP21693933745142405621627089387663589

private theorem hprime_2565 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (223, 1), (15683, 1), (439459, 1), (31408294056875873457071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP223
  · exact FacP1.primeP15683
  · exact FacP5.primeP439459
  · exact FacP24.primeP31408294056875873457071

private theorem hprime_2566 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (110829343, 1), (60660131304199599030513903013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP110829343
  · exact FacP28.primeP60660131304199599030513903013

private theorem hprime_2567 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (593, 1), (8789437312156345545138773896541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP0.primeP593
  · exact FacP29.primeP8789437312156345545138773896541

private theorem hprime_2568 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (12547, 1), (196530937, 1), (301928771, 1), (1210926559571891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12547
  · exact FacP10.primeP196530937
  · exact FacP10.primeP301928771
  · exact FacP19.primeP1210926559571891

private theorem hprime_2569 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (47, 1), (151, 1), (347, 1), (614633, 1), (1492583973984356914567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP0.primeP151
  · exact FacP0.primeP347
  · exact FacP5.primeP614633
  · exact FacP23.primeP1492583973984356914567

private theorem hprime_2570 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1723, 1), (310643, 1), (1684190756526354688995392827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1723
  · exact FacP4.primeP310643
  · exact FacP27.primeP1684190756526354688995392827

private theorem hprime_2571 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (1151, 1), (888651720287321048306185727707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1151
  · exact FacP28.primeP888651720287321048306185727707

private theorem hprime_2572 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (35141801, 1), (5129991066166798368974530747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP35141801
  · exact FacP27.primeP5129991066166798368974530747

private theorem hprime_2573 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (43, 1), (107, 2), (151, 1), (169313914243, 1), (3591161164021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP107
  · exact FacP0.primeP151
  · exact FacP14.primeP169313914243
  · exact FacP16.primeP3591161164021

private theorem hprime_2574 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (603389, 1), (1998517, 1), (747324352738025346174829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP5.primeP603389
  · exact FacP6.primeP1998517
  · exact FacP25.primeP747324352738025346174829

private theorem hprime_2575 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (188410284743, 1), (753426252077, 1), (1269573224629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP188410284743
  · exact FacP15.primeP753426252077
  · exact FacP15.primeP1269573224629

private theorem hprime_2576 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (53000862028587167947345407373030729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP53000862028587167947345407373030729

private theorem hprime_2577 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (32217827419, 1), (1118582674146588225408319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP32217827419
  · exact FacP25.primeP1118582674146588225408319

private theorem hprime_2578 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1872589, 1), (25291015485129447937451233759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1872589
  · exact FacP28.primeP25291015485129447937451233759

private theorem hprime_2579 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41268522437, 1), (93732716073663838705283303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP41268522437
  · exact FacP26.primeP93732716073663838705283303

private theorem hprime_2580 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (552560604836713001913755433767080787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP552560604836713001913755433767080787

private theorem hprime_2581 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (171049, 1), (5264246375799447537851993152537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP171049
  · exact FacP29.primeP5264246375799447537851993152537

private theorem hprime_2582 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (5631715164139, 1), (1493834869475009761471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP16.primeP5631715164139
  · exact FacP23.primeP1493834869475009761471

private theorem hprime_2583 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (233, 1), (102359, 1), (8098689479131, 1), (1002822339368611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP233
  · exact FacP3.primeP102359
  · exact FacP16.primeP8098689479131
  · exact FacP18.primeP1002822339368611

private theorem hprime_2584 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (337, 1), (1061, 1), (19810416167, 1), (7642326420963231769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP337
  · exact FacP0.primeP1061
  · exact FacP13.primeP19810416167
  · exact FacP22.primeP7642326420963231769

private theorem hprime_2585 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (409, 1), (720476365649, 1), (29937837311994996495061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP409
  · exact FacP15.primeP720476365649
  · exact FacP24.primeP29937837311994996495061

private theorem hprime_2586 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (23, 1), (29, 1), (670623500817547, 1), (142429618339042813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP18.primeP670623500817547
  · exact FacP20.primeP142429618339042813

private theorem hprime_2587 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (2143, 1), (2749, 1), (151624051753, 1), (266890574576301737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP2143
  · exact FacP0.primeP2749
  · exact FacP14.primeP151624051753
  · exact FacP21.primeP266890574576301737

private theorem hprime_2588 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (71, 1), (2334184094399, 1), (115547098907819381081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP71
  · exact FacP16.primeP2334184094399
  · exact FacP23.primeP115547098907819381081

private theorem hprime_2589 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (899902198380481198583646336805927847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP899902198380481198583646336805927847

private theorem hprime_2590 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (27217564064161, 1), (33061194078641649553099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP17.primeP27217564064161
  · exact FacP24.primeP33061194078641649553099

private theorem hprime_2591 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (599, 1), (1464058511, 1), (2088417647, 1), (98261052557471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP599
  · exact FacP11.primeP1464058511
  · exact FacP12.primeP2088417647
  · exact FacP17.primeP98261052557471

private theorem hprime_2592 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (1061, 1), (664061, 1), (53277312983, 1), (67506561419051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP1061
  · exact FacP5.primeP664061
  · exact FacP14.primeP53277312983
  · exact FacP17.primeP67506561419051

private theorem hprime_2593 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1129, 1), (17971, 1), (44346598636277254494145502803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1129
  · exact FacP1.primeP17971
  · exact FacP28.primeP44346598636277254494145502803

private theorem hprime_2594 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3866492080419166629462331890040552399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP3866492080419166629462331890040552399

private theorem hprime_2595 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (23, 2), (967, 1), (707214337544423042698732679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP967
  · exact FacP27.primeP707214337544423042698732679

private theorem hprime_2596 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (131, 1), (4418587, 1), (41105837, 1), (3279396766403990411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP131
  · exact FacP7.primeP4418587
  · exact FacP9.primeP41105837
  · exact FacP21.primeP3279396766403990411

private theorem hprime_2597 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (6011, 1), (138071, 1), (382786003, 1), (42263345349805753, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP6011
  · exact FacP3.primeP138071
  · exact FacP10.primeP382786003
  · exact FacP20.primeP42263345349805753

private theorem hprime_2598 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (54116630419372488204103853532247993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP54116630419372488204103853532247993

private theorem hprime_2599 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (23, 1), (29, 1), (41, 1), (20717943001447, 1), (101140626936488683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP17.primeP20717943001447
  · exact FacP20.primeP101140626936488683

private theorem hprime_2600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (59, 1), (163, 1), (75821, 1), (15857138616805703668786879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP59
  · exact FacP0.primeP163
  · exact FacP3.primeP75821
  · exact FacP26.primeP15857138616805703668786879

private theorem hprime_2601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (4441, 1), (1237091, 1), (55325219980520030741141677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP4441
  · exact FacP6.primeP1237091
  · exact FacP26.primeP55325219980520030741141677

private theorem hprime_2602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (21859, 1), (403229319013055754736545527283971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP21859
  · exact FacP29.primeP403229319013055754736545527283971

private theorem hprime_2603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (1327, 1), (1667, 1), (83521275557, 1), (1230653735689136071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP1327
  · exact FacP0.primeP1667
  · exact FacP14.primeP83521275557
  · exact FacP21.primeP1230653735689136071

private theorem hprime_2604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (233, 1), (6225119, 1), (132092779543, 1), (59398108262333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP233
  · exact FacP7.primeP6225119
  · exact FacP14.primeP132092779543
  · exact FacP17.primeP59398108262333

private theorem hprime_2605 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (31, 1), (716297655343331, 1), (46036337172676481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP18.primeP716297655343331
  · exact FacP20.primeP46036337172676481

private theorem hprime_2606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (3413, 1), (2683463, 1), (74019067749519585590022221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP3413
  · exact FacP6.primeP2683463
  · exact FacP26.primeP74019067749519585590022221

private theorem hprime_2607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (13759, 1), (46567, 1), (459671, 1), (24140239, 1), (6077231757983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP1.primeP13759
  · exact FacP2.primeP46567
  · exact FacP5.primeP459671
  · exact FacP8.primeP24140239
  · exact FacP16.primeP6077231757983

private theorem hprime_2608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (4003, 1), (432450123083087374176644068823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP4003
  · exact FacP28.primeP432450123083087374176644068823

private theorem hprime_2609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (3301, 1), (11587, 1), (232644609044159504860997579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP3301
  · exact FacP1.primeP11587
  · exact FacP26.primeP232644609044159504860997579

private theorem hprime_2610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (449567, 1), (1819423, 1), (2673173562749923725862081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP449567
  · exact FacP6.primeP1819423
  · exact FacP25.primeP2673173562749923725862081

private theorem hprime_2611 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (47, 1), (16444627706892269970447429150818519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP30.primeP16444627706892269970447429150818519

private theorem hprime_2612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (18620568887, 1), (46493221129, 1), (1037990151259279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP18620568887
  · exact FacP14.primeP46493221129
  · exact FacP18.primeP1037990151259279

private theorem hprime_2613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (739, 1), (380333, 1), (603375319, 1), (51953759740838976089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP739
  · exact FacP4.primeP380333
  · exact FacP11.primeP603375319
  · exact FacP22.primeP51953759740838976089

private theorem hprime_2614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (359, 1), (1051, 1), (1561367, 1), (28774987941215698905787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP1051
  · exact FacP6.primeP1561367
  · exact FacP24.primeP28774987941215698905787

private theorem hprime_2615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (103, 1), (92594134075072589681549670589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP103
  · exact FacP28.primeP92594134075072589681549670589

private theorem hprime_2616 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (913059023, 1), (157786719011, 1), (95936303257877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP11.primeP913059023
  · exact FacP14.primeP157786719011
  · exact FacP17.primeP95936303257877

private theorem hprime_2617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3389, 1), (6969661, 1), (58244281, 1), (6403121388261832369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3389
  · exact FacP7.primeP6969661
  · exact FacP9.primeP58244281
  · exact FacP22.primeP6403121388261832369

private theorem hprime_2618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (13613, 1), (165847929137736985422152688521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP13613
  · exact FacP28.primeP165847929137736985422152688521

private theorem hprime_2619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (919, 1), (91249, 1), (1917736607, 1), (3221843030102776117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP919
  · exact FacP3.primeP91249
  · exact FacP12.primeP1917736607
  · exact FacP21.primeP3221843030102776117

private theorem hprime_2620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1451, 1), (26701, 1), (3866704298341, 1), (58793430173871769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1451
  · exact FacP1.primeP26701
  · exact FacP16.primeP3866704298341
  · exact FacP20.primeP58793430173871769

private theorem hprime_2621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (269, 1), (61103382809017242542464231285853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP269
  · exact FacP29.primeP61103382809017242542464231285853

private theorem hprime_2622 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (17, 1), (23, 1), (1019, 1), (1051, 1), (19993, 1), (4684660993, 1), (4213431344233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1019
  · exact FacP0.primeP1051
  · exact FacP1.primeP19993
  · exact FacP12.primeP4684660993
  · exact FacP16.primeP4213431344233

private theorem hprime_2623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1642483, 1), (5361933805324236085240431168517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1642483
  · exact FacP29.primeP5361933805324236085240431168517

private theorem hprime_2624 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (37, 1), (47, 1), (103273625642400396888242485383049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP29.primeP103273625642400396888242485383049

private theorem hprime_2625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (113, 1), (830497, 1), (121948856357702174109865433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP113
  · exact FacP5.primeP830497
  · exact FacP26.primeP121948856357702174109865433

private theorem hprime_2626 : ∀ q e, (q, e) ∈ [(5, 2), (7, 4), (23, 1), (29, 1), (101, 1), (50263, 1), (70143889, 1), (51650428247797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP101
  · exact FacP2.primeP50263
  · exact FacP9.primeP70143889
  · exact FacP17.primeP51650428247797

private theorem hprime_2627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (33756118436529712834784324725461263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP33756118436529712834784324725461263

private theorem hprime_2628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7879, 1), (166022329471, 1), (686273783737985845321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7879
  · exact FacP14.primeP166022329471
  · exact FacP23.primeP686273783737985845321

private theorem hprime_2629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (54083307799345257054344756710359157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP54083307799345257054344756710359157

private theorem hprime_2630 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (227, 1), (352815553, 1), (97449792346529366828213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP10.primeP352815553
  · exact FacP24.primeP97449792346529366828213

private theorem hprime_2631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6771707, 1), (322731881311681015602975073253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP6771707
  · exact FacP28.primeP322731881311681015602975073253

private theorem hprime_2632 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (13, 1), (42979, 1), (455597, 1), (4166693538594540906517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP2.primeP42979
  · exact FacP5.primeP455597
  · exact FacP24.primeP4166693538594540906517

private theorem hprime_2633 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (8531182411, 1), (1107086855747178415747549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP13.primeP8531182411
  · exact FacP25.primeP1107086855747178415747549

private theorem hprime_2634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (6848601317036758639372318368110413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP30.primeP6848601317036758639372318368110413

private theorem hprime_2635 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (641, 1), (139858139, 1), (2001381292186079281645373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP641
  · exact FacP10.primeP139858139
  · exact FacP25.primeP2001381292186079281645373

private theorem hprime_2636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (727, 1), (1837919025049, 1), (671341477844485008271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP727
  · exact FacP16.primeP1837919025049
  · exact FacP23.primeP671341477844485008271

private theorem hprime_2637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31, 1), (173, 1), (197383, 1), (361459070993015653557979603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP173
  · exact FacP4.primeP197383
  · exact FacP27.primeP361459070993015653557979603

private theorem hprime_2638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4811900064168889, 1), (1828802113356258948503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP4811900064168889
  · exact FacP23.primeP1828802113356258948503

private theorem hprime_2639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (37, 1), (13513, 1), (58449530724439, 1), (2360865499915031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP1.primeP13513
  · exact FacP17.primeP58449530724439
  · exact FacP19.primeP2360865499915031

private theorem hprime_2640 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (89, 1), (97, 1), (6459157, 1), (16083626381223707896607249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP97
  · exact FacP7.primeP6459157
  · exact FacP26.primeP16083626381223707896607249

private theorem hprime_2641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (19278201866168171, 1), (24022643872519521851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP20.primeP19278201866168171
  · exact FacP22.primeP24022643872519521851

private theorem hprime_2642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (101, 1), (668567, 1), (8404819, 1), (13609330114215587149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP5.primeP668567
  · exact FacP7.primeP8404819
  · exact FacP22.primeP13609330114215587149

private theorem hprime_2643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (173, 1), (2111, 1), (1558807, 1), (1575264615285605311415767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP173
  · exact FacP0.primeP2111
  · exact FacP6.primeP1558807
  · exact FacP25.primeP1575264615285605311415767

private theorem hprime_2644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (617, 1), (2803, 1), (2031713, 1), (255208887506566835705711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP617
  · exact FacP0.primeP2803
  · exact FacP6.primeP2031713
  · exact FacP25.primeP255208887506566835705711

private theorem hprime_2645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (199, 1), (1517273, 1), (2969481862806257535883414049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP6.primeP1517273
  · exact FacP27.primeP2969481862806257535883414049

private theorem hprime_2646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (571, 1), (65529517, 1), (263870880731747636982241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP571
  · exact FacP9.primeP65529517
  · exact FacP25.primeP263870880731747636982241

private theorem hprime_2647 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (9062519, 1), (74662112922438246850278780463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP8.primeP9062519
  · exact FacP28.primeP74662112922438246850278780463

private theorem hprime_2648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (37354882043, 1), (400942329799774015365131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP37354882043
  · exact FacP25.primeP400942329799774015365131

private theorem hprime_2649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (2381, 1), (7543177, 1), (755489151546532956509123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2381
  · exact FacP7.primeP7543177
  · exact FacP25.primeP755489151546532956509123

private theorem hprime_2650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4282799, 1), (329701245001, 1), (634581211411431043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP4282799
  · exact FacP15.primeP329701245001
  · exact FacP21.primeP634581211411431043

private theorem hprime_2651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (59, 1), (323115682153969764028644601446613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP59
  · exact FacP29.primeP323115682153969764028644601446613

private theorem hprime_2652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (10091, 1), (2508307, 1), (169613904617, 1), (139937806625107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP10091
  · exact FacP6.primeP2508307
  · exact FacP14.primeP169613904617
  · exact FacP18.primeP139937806625107

private theorem hprime_2653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2185523, 1), (4023751800186610704115803315617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2185523
  · exact FacP29.primeP4023751800186610704115803315617

private theorem hprime_2654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (4998319, 1), (59394357475735534401654613067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP7.primeP4998319
  · exact FacP28.primeP59394357475735534401654613067

private theorem hprime_2655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1033, 1), (543930938132761, 1), (42025605950392453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1033
  · exact FacP18.primeP543930938132761
  · exact FacP20.primeP42025605950392453

private theorem hprime_2656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37557367591, 1), (7649187630157, 1), (30606417927247, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP37557367591
  · exact FacP16.primeP7649187630157
  · exact FacP17.primeP30606417927247

private theorem hprime_2657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1021, 1), (37495682383, 1), (23397893966888879612521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1021
  · exact FacP13.primeP37495682383
  · exact FacP24.primeP23397893966888879612521

private theorem hprime_2658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (53, 1), (1373, 1), (400598706828864898821161765179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1373
  · exact FacP28.primeP400598706828864898821161765179

private theorem hprime_2659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (653, 1), (46575961, 1), (1549886835168834399138061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP653
  · exact FacP9.primeP46575961
  · exact FacP25.primeP1549886835168834399138061

private theorem hprime_2660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (331, 1), (683, 1), (104900449, 1), (1641901599715502272009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP331
  · exact FacP0.primeP683
  · exact FacP9.primeP104900449
  · exact FacP23.primeP1641901599715502272009

private theorem hprime_2661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (193, 1), (59197, 1), (581173, 1), (42710556053886200894569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP193
  · exact FacP2.primeP59197
  · exact FacP5.primeP581173
  · exact FacP24.primeP42710556053886200894569

private theorem hprime_2662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (89, 1), (505907, 1), (3855886304783, 1), (1046168702843437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP89
  · exact FacP5.primeP505907
  · exact FacP16.primeP3855886304783
  · exact FacP18.primeP1046168702843437

private theorem hprime_2663 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (89, 1), (571, 1), (1511, 1), (2297, 1), (544469803237, 1), (1865055819173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP571
  · exact FacP0.primeP1511
  · exact FacP0.primeP2297
  · exact FacP15.primeP544469803237
  · exact FacP16.primeP1865055819173

private theorem hprime_2664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (59, 1), (1936911833395897, 1), (4048766098208146069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP59
  · exact FacP19.primeP1936911833395897
  · exact FacP21.primeP4048766098208146069

private theorem hprime_2665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1493, 1), (22458217, 1), (34174211, 1), (1092503118952188451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1493
  · exact FacP8.primeP22458217
  · exact FacP9.primeP34174211
  · exact FacP21.primeP1092503118952188451

private theorem hprime_2666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (92051, 1), (132347, 1), (166399, 1), (441725530350467345921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP92051
  · exact FacP3.primeP132347
  · exact FacP4.primeP166399
  · exact FacP23.primeP441725530350467345921

private theorem hprime_2667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67, 1), (286982998366174737973109544650777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP67
  · exact FacP29.primeP286982998366174737973109544650777

private theorem hprime_2668 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (457, 1), (189032982885731, 1), (419348107939399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP457
  · exact FacP18.primeP189032982885731
  · exact FacP18.primeP419348107939399

private theorem hprime_2669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (77088223, 1), (322639422013, 1), (11623761080143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP9.primeP77088223
  · exact FacP15.primeP322639422013
  · exact FacP16.primeP11623761080143

private theorem hprime_2670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (41, 1), (5793573855783525260552172429772199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP41
  · exact FacP30.primeP5793573855783525260552172429772199

private theorem hprime_2671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (10588768357, 1), (19123760473, 1), (74924405010971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP13.primeP10588768357
  · exact FacP13.primeP19123760473
  · exact FacP17.primeP74924405010971

private theorem hprime_2672 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (557, 1), (339389919431239, 1), (947013392975290097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP557
  · exact FacP18.primeP339389919431239
  · exact FacP21.primeP947013392975290097

private theorem hprime_2673 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1274018620382947, 1), (140496493209980976911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP19.primeP1274018620382947
  · exact FacP23.primeP140496493209980976911

private theorem hprime_2674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1609, 1), (868198703887, 1), (2761494071526940702859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1609
  · exact FacP15.primeP868198703887
  · exact FacP23.primeP2761494071526940702859

private theorem hprime_2675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (43, 1), (6360659, 1), (87806491, 1), (661579606391119399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP7.primeP6360659
  · exact FacP9.primeP87806491
  · exact FacP21.primeP661579606391119399

private theorem hprime_2676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (226163325175031479209667158270746713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP226163325175031479209667158270746713

private theorem hprime_2677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3671, 1), (42667, 1), (726521, 1), (122104757, 1), (64385549369633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3671
  · exact FacP2.primeP42667
  · exact FacP5.primeP726521
  · exact FacP10.primeP122104757
  · exact FacP17.primeP64385549369633

private theorem hprime_2678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (1823, 1), (23933510063, 1), (91646973978925576909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1823
  · exact FacP13.primeP23933510063
  · exact FacP23.primeP91646973978925576909

private theorem hprime_2679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8784560553103475197121748124627919543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP8784560553103475197121748124627919543

private theorem hprime_2680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (903403613193412348975292747567500217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP903403613193412348975292747567500217

private theorem hprime_2681 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (1021066247016906634687902669978029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP1021066247016906634687902669978029

private theorem hprime_2682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (71, 1), (6949, 1), (406579, 1), (28347242491, 1), (396696661513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP71
  · exact FacP0.primeP6949
  · exact FacP5.primeP406579
  · exact FacP13.primeP28347242491
  · exact FacP15.primeP396696661513

private theorem hprime_2683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (823, 1), (103841, 1), (132421947637672851911013179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP823
  · exact FacP3.primeP103841
  · exact FacP26.primeP132421947637672851911013179

private theorem hprime_2684 : ∀ q e, (q, e) ∈ [(5, 2), (7, 3), (1033, 1), (1451, 1), (1640467, 1), (6400659352243724397629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1033
  · exact FacP0.primeP1451
  · exact FacP6.primeP1640467
  · exact FacP24.primeP6400659352243724397629

private theorem hprime_2685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (139396435374371476316065472697610033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP139396435374371476316065472697610033

private theorem hprime_2686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5381, 1), (6030769, 1), (40528301431, 1), (6676613635860269, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5381
  · exact FacP7.primeP6030769
  · exact FacP13.primeP40528301431
  · exact FacP19.primeP6676613635860269

private theorem hprime_2687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (110056188481429, 1), (153253426285554428611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP18.primeP110056188481429
  · exact FacP23.primeP153253426285554428611

private theorem hprime_2688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (125269, 1), (431161292859441432698958985691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP125269
  · exact FacP28.primeP431161292859441432698958985691

private theorem hprime_2689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1549, 1), (577005657745583365463698633652713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1549
  · exact FacP30.primeP577005657745583365463698633652713

private theorem hprime_2690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (43, 1), (1217, 1), (3329, 1), (1727692117, 1), (674169063362425273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP0.primeP1217
  · exact FacP0.primeP3329
  · exact FacP11.primeP1727692117
  · exact FacP21.primeP674169063362425273

private theorem hprime_2691 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (291317053249, 1), (5392375812620596197149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP15.primeP291317053249
  · exact FacP24.primeP5392375812620596197149

private theorem hprime_2692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (24038692044328813899567859706600561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP24038692044328813899567859706600561

private theorem hprime_2693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (97, 1), (769, 1), (56951, 1), (9145793017502395285165777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP769
  · exact FacP2.primeP56951
  · exact FacP26.primeP9145793017502395285165777

private theorem hprime_2694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (599, 1), (3469, 1), (806819695424648270279305733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP599
  · exact FacP0.primeP3469
  · exact FacP27.primeP806819695424648270279305733

private theorem hprime_2695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (7377273247241, 1), (174070690745405539213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP16.primeP7377273247241
  · exact FacP23.primeP174070690745405539213

private theorem hprime_2696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (317, 1), (23944064143582879, 1), (37306369635035701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP317
  · exact FacP20.primeP23944064143582879
  · exact FacP20.primeP37306369635035701

private theorem hprime_2697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (269, 1), (49451, 1), (168723019, 1), (67975896993859479071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP269
  · exact FacP2.primeP49451
  · exact FacP10.primeP168723019
  · exact FacP22.primeP67975896993859479071

private theorem hprime_2698 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (10247, 1), (17257, 1), (1010461840129199758386665597, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP10247
  · exact FacP1.primeP17257
  · exact FacP27.primeP1010461840129199758386665597

private theorem hprime_2699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (691, 2), (42282523, 1), (49506145712882393963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP691
  · exact FacP9.primeP42282523
  · exact FacP22.primeP49506145712882393963

private theorem hprime_2700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (3229, 1), (14254665756589609224544334029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP3229
  · exact FacP27.primeP14254665756589609224544334029

private theorem hprime_2701 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2953, 1), (37273, 1), (7003855002590298575364258791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2953
  · exact FacP2.primeP37273
  · exact FacP27.primeP7003855002590298575364258791

private theorem hprime_2702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (23537, 1), (38841669027799445347801926701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP23537
  · exact FacP28.primeP38841669027799445347801926701

private theorem hprime_2703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (853, 1), (42465169, 1), (24654960636321536067186491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP853
  · exact FacP9.primeP42465169
  · exact FacP26.primeP24654960636321536067186491

private theorem hprime_2704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (178302253, 1), (316784169373236321789671987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP178302253
  · exact FacP27.primeP316784169373236321789671987

private theorem hprime_2705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 2), (4759, 1), (5087, 1), (19013, 1), (167117, 1), (315992023025306657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP4759
  · exact FacP0.primeP5087
  · exact FacP1.primeP19013
  · exact FacP4.primeP167117
  · exact FacP21.primeP315992023025306657

private theorem hprime_2706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (7765019, 1), (6052307758812429831958625297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP7.primeP7765019
  · exact FacP27.primeP6052307758812429831958625297

private theorem hprime_2707 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (648079, 1), (55316700053, 1), (910035430307957771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP5.primeP648079
  · exact FacP14.primeP55316700053
  · exact FacP21.primeP910035430307957771

private theorem hprime_2708 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (101, 1), (685720866079, 1), (198332362389841861141, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP15.primeP685720866079
  · exact FacP23.primeP198332362389841861141

private theorem hprime_2709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (1021, 1), (15520633, 1), (403780683797, 1), (2632556196241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1021
  · exact FacP8.primeP15520633
  · exact FacP15.primeP403780683797
  · exact FacP16.primeP2632556196241

private theorem hprime_2710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1721, 1), (6997, 1), (8543, 1), (13613, 1), (6264860073282751116773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1721
  · exact FacP0.primeP6997
  · exact FacP0.primeP8543
  · exact FacP1.primeP13613
  · exact FacP24.primeP6264860073282751116773

private theorem hprime_2711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (19, 1), (43, 1), (47, 1), (248546569, 1), (3858251654016109691093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP0.primeP47
  · exact FacP10.primeP248546569
  · exact FacP24.primeP3858251654016109691093

private theorem hprime_2712 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (293, 1), (8429, 1), (72280946452701544352010345007, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP293
  · exact FacP0.primeP8429
  · exact FacP28.primeP72280946452701544352010345007

private theorem hprime_2713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (131, 1), (8278556606184653, 1), (475782678935149933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP131
  · exact FacP19.primeP8278556606184653
  · exact FacP21.primeP475782678935149933

private theorem hprime_2714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (967, 1), (199312209227, 1), (356198695077754865929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP967
  · exact FacP14.primeP199312209227
  · exact FacP23.primeP356198695077754865929

private theorem hprime_2715 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (73, 1), (97, 2), (853, 1), (182779, 1), (122131214447233687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP73
  · exact FacP0.primeP97
  · exact FacP0.primeP853
  · exact FacP4.primeP182779
  · exact FacP20.primeP122131214447233687

private theorem hprime_2716 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (41, 1), (53, 1), (233, 1), (701, 1), (4283, 1), (2524312093, 1), (9302584402883, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP233
  · exact FacP0.primeP701
  · exact FacP0.primeP4283
  · exact FacP12.primeP2524312093
  · exact FacP16.primeP9302584402883

private theorem hprime_2717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (211, 1), (931639, 1), (21124516520443731369093337, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP211
  · exact FacP5.primeP931639
  · exact FacP26.primeP21124516520443731369093337

private theorem hprime_2718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3251, 1), (348922945070087, 1), (344204420171865493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3251
  · exact FacP18.primeP348922945070087
  · exact FacP21.primeP344204420171865493

private theorem hprime_2719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (431, 1), (1471, 1), (6012400193, 1), (234063584564086638419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP431
  · exact FacP0.primeP1471
  · exact FacP12.primeP6012400193
  · exact FacP23.primeP234063584564086638419

private theorem hprime_2720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (101, 1), (617, 1), (661, 1), (11981, 1), (82908227, 1), (863400304500299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP617
  · exact FacP0.primeP661
  · exact FacP1.primeP11981
  · exact FacP9.primeP82908227
  · exact FacP18.primeP863400304500299

private theorem hprime_2721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (43, 1), (47, 1), (257, 1), (885602931632243636355333586603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP47
  · exact FacP0.primeP257
  · exact FacP28.primeP885602931632243636355333586603

private theorem hprime_2722 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (971, 1), (167882557, 1), (1094549486649540726252971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP971
  · exact FacP10.primeP167882557
  · exact FacP25.primeP1094549486649540726252971

private theorem hprime_2723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (892077462927993196888200144971889997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP892077462927993196888200144971889997

private theorem hprime_2724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53977853872957318547221423663337843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP53977853872957318547221423663337843

private theorem hprime_2725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (37, 1), (174991, 1), (3052421, 1), (325525257906912269533, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP37
  · exact FacP4.primeP174991
  · exact FacP7.primeP3052421
  · exact FacP23.primeP325525257906912269533

private theorem hprime_2726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2357, 1), (8863, 1), (89443, 1), (477330427423807802971963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2357
  · exact FacP0.primeP8863
  · exact FacP3.primeP89443
  · exact FacP25.primeP477330427423807802971963

private theorem hprime_2727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (947, 1), (18793, 1), (48840289, 1), (9023533775385099463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP947
  · exact FacP1.primeP18793
  · exact FacP9.primeP48840289
  · exact FacP22.primeP9023533775385099463

private theorem hprime_2728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (101, 1), (167, 1), (5891579, 1), (72653832767, 1), (5862804978817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP101
  · exact FacP0.primeP167
  · exact FacP7.primeP5891579
  · exact FacP14.primeP72653832767
  · exact FacP16.primeP5862804978817

private theorem hprime_2729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (109, 1), (20249, 1), (84512705208297090200862954487, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP109
  · exact FacP1.primeP20249
  · exact FacP28.primeP84512705208297090200862954487

private theorem hprime_2730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (1063, 1), (61613, 1), (282299, 1), (3710038156901974804033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP1063
  · exact FacP2.primeP61613
  · exact FacP4.primeP282299
  · exact FacP24.primeP3710038156901974804033

private theorem hprime_2731 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (1470419, 1), (234509161, 1), (89357653903714061993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1470419
  · exact FacP10.primeP234509161
  · exact FacP23.primeP89357653903714061993

private theorem hprime_2732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11311, 1), (78827977842365767937173430654243, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11311
  · exact FacP29.primeP78827977842365767937173430654243

private theorem hprime_2733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7043, 1), (126576933389039996419773479997821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7043
  · exact FacP29.primeP126576933389039996419773479997821

private theorem hprime_2734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (891452960111200314503554139016844409, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP891452960111200314503554139016844409

private theorem hprime_2735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (683, 1), (13685641, 1), (10914021915144731563613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP683
  · exact FacP8.primeP13685641
  · exact FacP24.primeP10914021915144731563613

private theorem hprime_2736 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (10607, 1), (357565027957080964094679975457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP1.primeP10607
  · exact FacP28.primeP357565027957080964094679975457

private theorem hprime_2737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (251, 1), (557, 1), (342364388036551, 1), (18619005518085059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP0.primeP557
  · exact FacP18.primeP342364388036551
  · exact FacP20.primeP18619005518085059

private theorem hprime_2738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (599, 1), (357989889101147, 1), (1056329684611001089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP599
  · exact FacP18.primeP357989889101147
  · exact FacP21.primeP1056329684611001089

private theorem hprime_2739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (32377, 1), (270658842350111920442078428488859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP32377
  · exact FacP29.primeP270658842350111920442078428488859

private theorem hprime_2740 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (7489, 1), (23798659118811109445487678429251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP7489
  · exact FacP29.primeP23798659118811109445487678429251

private theorem hprime_2741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2026516673, 1), (450998859309924330386911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP12.primeP2026516673
  · exact FacP25.primeP450998859309924330386911

private theorem hprime_2742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (383, 1), (1019, 1), (5775994270835301786626589751, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP383
  · exact FacP0.primeP1019
  · exact FacP27.primeP5775994270835301786626589751

private theorem hprime_2743 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (208062409, 1), (17784456634709, 1), (208102495510033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP208062409
  · exact FacP17.primeP17784456634709
  · exact FacP18.primeP208102495510033

private theorem hprime_2744 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (97, 1), (661, 1), (1234243, 1), (5033863, 1), (26309575211907311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP661
  · exact FacP6.primeP1234243
  · exact FacP7.primeP5033863
  · exact FacP20.primeP26309575211907311

private theorem hprime_2745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (9655695153701, 1), (4855448790220704116887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP16.primeP9655695153701
  · exact FacP24.primeP4855448790220704116887

private theorem hprime_2746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47344089795657335762060756372136433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP47344089795657335762060756372136433

private theorem hprime_2747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3447221, 1), (44900559629, 1), (2521949973421233167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3447221
  · exact FacP14.primeP44900559629
  · exact FacP21.primeP2521949973421233167

private theorem hprime_2748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13037, 1), (3547984534096567, 1), (83219559714538901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP13037
  · exact FacP19.primeP3547984534096567
  · exact FacP20.primeP83219559714538901

private theorem hprime_2749 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2441, 1), (4359748330843921, 1), (60506504696851391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2441
  · exact FacP19.primeP4359748330843921
  · exact FacP20.primeP60506504696851391

private theorem hprime_2750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (487, 1), (12889, 1), (221581, 1), (6296540392380190198895147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP487
  · exact FacP1.primeP12889
  · exact FacP4.primeP221581
  · exact FacP26.primeP6296540392380190198895147

private theorem hprime_2751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (227, 1), (2693774089222759, 1), (1455803673101362061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP227
  · exact FacP19.primeP2693774089222759
  · exact FacP21.primeP1455803673101362061

private theorem hprime_2752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (277, 1), (1677083, 1), (18849762463414134183839171963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP277
  · exact FacP6.primeP1677083
  · exact FacP27.primeP18849762463414134183839171963

private theorem hprime_2753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4017741597930283, 1), (311130952175052562829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP19.primeP4017741597930283
  · exact FacP23.primeP311130952175052562829

private theorem hprime_2754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (890034448761412721067920483274207709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP31.primeP890034448761412721067920483274207709

private theorem hprime_2755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3671, 1), (630583, 1), (55541561, 1), (7398060499, 1), (9204339311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3671
  · exact FacP5.primeP630583
  · exact FacP9.primeP55541561
  · exact FacP12.primeP7398060499
  · exact FacP13.primeP9204339311

private theorem hprime_2756 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (587, 1), (1547213, 1), (195959162251978594520784923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP587
  · exact FacP6.primeP1547213
  · exact FacP26.primeP195959162251978594520784923

private theorem hprime_2757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 2), (151, 1), (193, 1), (984125218481, 1), (1828804163285699, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP151
  · exact FacP0.primeP193
  · exact FacP15.primeP984125218481
  · exact FacP19.primeP1828804163285699

private theorem hprime_2758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (193489587833571533331277572852925813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP193489587833571533331277572852925813

private theorem hprime_2759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (739, 1), (332251, 1), (3623168143907677310196406891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP739
  · exact FacP4.primeP332251
  · exact FacP27.primeP3623168143907677310196406891

private theorem hprime_2760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (349, 1), (2957, 1), (301813, 1), (15863548829, 1), (10998284503571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP349
  · exact FacP0.primeP2957
  · exact FacP4.primeP301813
  · exact FacP13.primeP15863548829
  · exact FacP16.primeP10998284503571

private theorem hprime_2761 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (35583230547122863414019833802216837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP35583230547122863414019833802216837

private theorem hprime_2762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (172179245603777, 1), (1752866867992506494621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP18.primeP172179245603777
  · exact FacP23.primeP1752866867992506494621

private theorem hprime_2763 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (24473, 1), (56857, 1), (127842430374011312234782411, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP24473
  · exact FacP2.primeP56857
  · exact FacP26.primeP127842430374011312234782411

private theorem hprime_2764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10271, 1), (5250505104827472362049532539859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10271
  · exact FacP29.primeP5250505104827472362049532539859

private theorem hprime_2765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (41, 1), (34919, 1), (9699306596735174565988469389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP2.primeP34919
  · exact FacP27.primeP9699306596735174565988469389

private theorem hprime_2766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (5087, 1), (6701327806868887, 1), (15098322514196693, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP5087
  · exact FacP19.primeP6701327806868887
  · exact FacP19.primeP15098322514196693

private theorem hprime_2767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47097541, 1), (1053734189, 1), (17914591074699697537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP47097541
  · exact FacP11.primeP1053734189
  · exact FacP22.primeP17914591074699697537

private theorem hprime_2768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (22859, 1), (168269380851374062651864962174001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP22859
  · exact FacP29.primeP168269380851374062651864962174001

private theorem hprime_2769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (277, 1), (18049, 1), (469195159742016350336775503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP277
  · exact FacP1.primeP18049
  · exact FacP27.primeP469195159742016350336775503

private theorem hprime_2770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (971, 1), (915360898422084892202420885491897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP971
  · exact FacP30.primeP915360898422084892202420885491897

private theorem hprime_2771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (719, 1), (13527744242993, 1), (15679280871337045783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP719
  · exact FacP17.primeP13527744242993
  · exact FacP22.primeP15679280871337045783

private theorem hprime_2772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (30047321, 1), (291130824063698140334756000339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP30047321
  · exact FacP28.primeP291130824063698140334756000339

private theorem hprime_2773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2178734866955600005339359451002442361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP2178734866955600005339359451002442361

private theorem hprime_2774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1204529, 1), (339837392987, 1), (2170901281141988861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1204529
  · exact FacP15.primeP339837392987
  · exact FacP21.primeP2170901281141988861

private theorem hprime_2775 : ∀ q e, (q, e) ∈ [(5, 2), (7, 2), (17, 1), (24527, 1), (118347394878287, 1), (2226782072176357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP24527
  · exact FacP18.primeP118347394878287
  · exact FacP19.primeP2226782072176357

private theorem hprime_2776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1039, 1), (69401, 1), (726611, 1), (1421022289, 1), (11933319516719, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1039
  · exact FacP3.primeP69401
  · exact FacP5.primeP726611
  · exact FacP11.primeP1421022289
  · exact FacP16.primeP11933319516719

private theorem hprime_2777 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (41, 1), (29819, 1), (673968382361, 1), (1237398186093131, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP2.primeP29819
  · exact FacP15.primeP673968382361
  · exact FacP19.primeP1237398186093131

private theorem hprime_2778 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (1409, 1), (6514401253, 1), (4208143275026267630987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1409
  · exact FacP12.primeP6514401253
  · exact FacP24.primeP4208143275026267630987

private theorem hprime_2779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (73, 1), (883, 1), (859724083818710079361579510009, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP73
  · exact FacP0.primeP883
  · exact FacP28.primeP859724083818710079361579510009

private theorem hprime_2780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (258253, 1), (562973, 1), (6204937710889780023776971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP258253
  · exact FacP5.primeP562973
  · exact FacP26.primeP6204937710889780023776971

private theorem hprime_2781 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (67, 1), (7523, 1), (14723, 1), (68488727, 1), (69899128504461869, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP0.primeP7523
  · exact FacP1.primeP14723
  · exact FacP9.primeP68488727
  · exact FacP20.primeP69899128504461869

private theorem hprime_2782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3315311063, 1), (2637285078165546859667492833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP3315311063
  · exact FacP27.primeP2637285078165546859667492833

private theorem hprime_2783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (283, 1), (13391059568912497, 1), (18025731562425383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP19.primeP13391059568912497
  · exact FacP20.primeP18025731562425383

private theorem hprime_2784 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (393464547511307, 1), (2204404694763250741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP18.primeP393464547511307
  · exact FacP21.primeP2204404694763250741

private theorem hprime_2785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (173, 1), (227219, 1), (97808823687558962248861198961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP173
  · exact FacP4.primeP227219
  · exact FacP28.primeP97808823687558962248861198961

private theorem hprime_2786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (397, 1), (2129, 1), (32293627, 1), (91206428683, 1), (206576764951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP397
  · exact FacP0.primeP2129
  · exact FacP9.primeP32293627
  · exact FacP14.primeP91206428683
  · exact FacP14.primeP206576764951

private theorem hprime_2787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2178085975296998858632149424820247011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP2178085975296998858632149424820247011

private theorem hprime_2788 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (70327, 1), (87069171423515692806422458499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP3.primeP70327
  · exact FacP28.primeP87069171423515692806422458499

private theorem hprime_2789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (43, 1), (8501, 1), (849931, 1), (8058019, 1), (183786473619984229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP0.primeP8501
  · exact FacP5.primeP849931
  · exact FacP7.primeP8058019
  · exact FacP20.primeP183786473619984229

private theorem hprime_2790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (278177, 1), (40399732126851381443085462359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP4.primeP278177
  · exact FacP28.primeP40399732126851381443085462359

private theorem hprime_2791 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (41, 1), (397, 1), (769, 1), (267972763843, 1), (276902469863891, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP397
  · exact FacP0.primeP769
  · exact FacP15.primeP267972763843
  · exact FacP18.primeP276902469863891

private theorem hprime_2792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43880861447, 1), (20228725306065574440444179, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP43880861447
  · exact FacP26.primeP20228725306065574440444179

private theorem hprime_2793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (674371, 1), (13630577372246518104127297649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP5.primeP674371
  · exact FacP27.primeP13630577372246518104127297649

private theorem hprime_2794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (827, 1), (6679, 1), (9757282787224991509481519341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP827
  · exact FacP0.primeP6679
  · exact FacP27.primeP9757282787224991509481519341

private theorem hprime_2795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (38453, 1), (122403148275973, 1), (1856808742820440117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP38453
  · exact FacP18.primeP122403148275973
  · exact FacP21.primeP1856808742820440117

private theorem hprime_2796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1093, 1), (788897, 1), (12862625301467, 1), (80010845676241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1093
  · exact FacP5.primeP788897
  · exact FacP16.primeP12862625301467
  · exact FacP17.primeP80010845676241

private theorem hprime_2797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1226803, 1), (318032345768145617552328448969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1226803
  · exact FacP28.primeP318032345768145617552328448969

private theorem hprime_2798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (354224747, 1), (524433331, 1), (860257253, 1), (5551679729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP354224747
  · exact FacP11.primeP524433331
  · exact FacP11.primeP860257253
  · exact FacP12.primeP5551679729

private theorem hprime_2799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (227, 1), (134205744793825767845758662644249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP227
  · exact FacP29.primeP134205744793825767845758662644249

def facTablePart_06 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 14939713127, Q := 14221509120, lo := 4359604, hi := 8719205, k := 428586828215, N0 := 3491174640075040834614114511610445385, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (19, 1), (29, 1), (67, 1), (12919, 1), (72796852808196326585609, 1)], hprime := hprime_2400, heq := rfl },
  { C := 125067215, D := 65691648, P := 172768264961, Q := 164462659200, lo := 43601923, hi := 87203842, k := 495566369585, N0 := 466890365092496317618071218764267998415, pe := [(5, 1), (7, 1), (23, 1), (683, 1), (3511, 1), (9209, 1), (254705677789, 1), (103113706721731, 1)], hprime := hprime_2401, heq := rfl },
  { C := 125067215, D := 65691648, P := 122927888257, Q := 117018316800, lo := 4363444, hi := 8726885, k := 3523421978545, N0 := 236367575111148675612371876686125285455, pe := [(5, 1), (7, 1), (17, 1), (842449, 1), (2301287, 1), (2984759719, 1), (68651045535637, 1)], hprime := hprime_2402, heq := rfl },
  { C := 125067215, D := 65691648, P := 122924464511, Q := 117015057600, lo := 4370841, hi := 8741680, k := 3517360742735, N0 := 236354408743184728260443708708836761265, pe := [(5, 1), (7, 1), (23, 1), (1682574217, 1), (174499263215358094084298869, 1)], hprime := hprime_2403, heq := rfl },
  { C := 125067215, D := 65691648, P := 6717377311, Q := 6394449600, lo := 4371936, hi := 8743869, k := 192162922735, N0 := 705807946352291524190634289517461265, pe := [(5, 1), (7, 1), (20165941324351186405446693986213179, 1)], hprime := hprime_2404, heq := rfl },
  { C := 125067215, D := 65691648, P := 85025348713, Q := 80937884160, lo := 4386432, hi := 8772860, k := 2424268247065, N0 := 113079505515863915294479706294046044135, pe := [(5, 1), (7, 2), (19, 1), (139, 1), (197, 1), (331, 1), (14766352661, 1), (181502227299592489, 1)], hprime := hprime_2405, heq := rfl },
  { C := 125067215, D := 65691648, P := 10305548399, Q := 9810124800, lo := 4397659, hi := 8795316, k := 293084702015, N0 := 1661228110481615071849443542688225985, pe := [(5, 1), (7, 1), (457, 1), (73771, 1), (94141734047, 1), (14954681323955719, 1)], hprime := hprime_2406, heq := rfl },
  { C := 125067215, D := 65691648, P := 176419991543, Q := 167938868160, lo := 4401637, hi := 8803270, k := 5012763692615, N0 := 486835960983168135745428921039748870585, pe := [(5, 1), (7, 1), (23, 1), (1571, 1), (502507, 1), (90127003, 1), (8499894584695584767, 1)], hprime := hprime_2407, heq := rfl },
  { C := 125067215, D := 65691648, P := 65364654793, Q := 62222348160, lo := 4414794, hi := 8829586, k := 1851723423865, N0 := 66830236855791211140341923945915539335, pe := [(5, 1), (7, 1), (21649, 1), (225149, 1), (391739255091075330158097281, 1)], hprime := hprime_2408, heq := rfl },
  { C := 125067215, D := 65691648, P := 15463278289, Q := 14719904640, lo := 4415071, hi := 8830139, k := 438033698305, N0 := 3740160163371837797634844771387716095, pe := [(5, 1), (7, 1), (66132019, 1), (1319124397, 1), (1224967654982460019, 1)], hprime := hprime_2409, heq := rfl },
  { C := 125067215, D := 65691648, P := 176399533691, Q := 167919393600, lo := 4423458, hi := 8846912, k := 4987457265035, N0 := 486723058940674625709773183285424398965, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (131, 1), (1549, 1), (18477061, 1), (3042667991911685115919, 1)], hprime := hprime_2410, heq := rfl },
  { C := 125067215, D := 65691648, P := 12759912923, Q := 12146499456, lo := 4427137, hi := 8854271, k := 360469367531, N0 := 2546727497899819575877440049564480789, pe := [(7, 1), (13, 1), (17, 1), (23, 1), (929, 1), (79907, 1), (942449, 1), (1023071366538573827, 1)], hprime := hprime_2411, heq := rfl },
  { C := 125067215, D := 65691648, P := 122893650797, Q := 116985724800, lo := 4438584, hi := 8877165, k := 3462809620445, N0 := 236235927933589301738136654945040363555, pe := [(5, 1), (7, 1), (109, 1), (2963, 1), (812372580709, 1), (25725539872283265691, 1)], hprime := hprime_2412, heq := rfl },
  { C := 125067215, D := 65691648, P := 176375666197, Q := 167896673280, lo := 4449197, hi := 8898391, k := 4957933099525, N0 := 486591356439277865851224830177859642875, pe := [(5, 3), (7, 1), (23, 1), (67, 1), (307, 1), (69203, 1), (16985971889139668550095509, 1)], hprime := hprime_2413, heq := rfl },
  { C := 125067215, D := 65691648, P := 50298211937, Q := 47880201600, lo := 4452265, hi := 8904527, k := 1412912128145, N0 := 39572377983590984501178721379855359855, pe := [(5, 1), (7, 1), (134707426751, 1), (8393296481341546507108603, 1)], hprime := hprime_2414, heq := rfl },
  { C := 125067215, D := 65691648, P := 6697575811, Q := 6375600000, lo := 4454518, hi := 8909033, k := 188044463635, N0 := 701652912007193225617689387379536365, pe := [(5, 1), (7, 2), (23, 1), (131, 1), (950510931551295712616335183429, 1)], hprime := hprime_2415, heq := rfl },
  { C := 125067215, D := 65691648, P := 10304418931, Q := 9809049600, lo := 4456520, hi := 8913036, k := 289182034435, N0 := 1660863990727476197131679787347629565, pe := [(5, 1), (7, 1), (79, 1), (5101, 1), (6779, 1), (17370726249231225190993199, 1)], hprime := hprime_2416, heq := rfl },
  { C := 125067215, D := 65691648, P := 176365437271, Q := 167886936000, lo := 4460322, hi := 8920641, k := 4945279885735, N0 := 486534917965551452895270043990819954265, pe := [(5, 1), (7, 1), (23, 1), (604391202441678823472385147814683173, 1)], hprime := hprime_2417, heq := rfl },
  { C := 125067215, D := 65691648, P := 14868618307, Q := 14153832000, lo := 4463317, hi := 8926630, k := 416635766995, N0 := 3458026213066575701121890854675593005, pe := [(5, 1), (7, 2), (23, 1), (37, 1), (593, 1), (37048397, 1), (754933193956724526719, 1)], hprime := hprime_2418, heq := rfl },
  { C := 125067215, D := 65691648, P := 122873108321, Q := 116966169600, lo := 4484944, hi := 8969886, k := 3426442205585, N0 := 236156957229272450368311743800976418415, pe := [(5, 1), (7, 1), (191, 1), (86767, 1), (659073361577, 1), (617747494152717101, 1)], hprime := hprime_2419, heq := rfl },
  { C := 125067215, D := 65691648, P := 1055978657, Q := 1005214080, lo := 4509672, hi := 9019341, k := 29285577425, N0 := 17442042302749568773502029498780975, pe := [(5, 2), (13, 1), (17, 1), (23, 1), (137257857979536248463521774533, 1)], hprime := hprime_2420, heq := rfl },
  { C := 125067215, D := 65691648, P := 176317702283, Q := 167841495360, lo := 4513002, hi := 9026000, k := 4886231554715, N0 := 486271581701347633169304138599840048485, pe := [(5, 1), (7, 1), (23, 1), (1049, 1), (28387, 1), (48731, 1), (376133, 1), (1106728928109238373, 1)], hprime := hprime_2421, heq := rfl },
  { C := 125067215, D := 65691648, P := 172754626393, Q := 164449676160, lo := 45135048, hi := 90270093, k := 478695417865, N0 := 466816653684082210197686057760645945335, pe := [(5, 1), (7, 1), (23, 1), (313, 1), (4431467927, 1), (418079153228335294674997, 1)], hprime := hprime_2422, heq := rfl },
  { C := 125067215, D := 65691648, P := 176314292641, Q := 167838249600, lo := 4516813, hi := 9033624, k := 4882013816785, N0 := 486252774695912030966303827930014087215, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (79, 1), (331, 1), (391524654932499123898676177893, 1)], hprime := hprime_2423, heq := rfl },
  { C := 125067215, D := 65691648, P := 1497060101, Q := 1425091200, lo := 4518513, hi := 9037023, k := 41436906485, N0 := 35056255543828676312460358826261515, pe := [(5, 1), (13, 1), (19, 1), (107, 1), (50723, 1), (643633, 1), (8125901543872056473, 1)], hprime := hprime_2424, heq := rfl },
  { C := 125067215, D := 65691648, P := 43062161789, Q := 40992013440, lo := 4531124, hi := 9062246, k := 1188593850605, N0 := 29005390089478593832070626389648811795, pe := [(5, 1), (7, 1), (127, 1), (241, 1), (1291, 1), (20973149880583248354826119101, 1)], hprime := hprime_2425, heq := rfl },
  { C := 125067215, D := 65691648, P := 176293834789, Q := 167818775040, lo := 4539822, hi := 9079641, k := 4856707389205, N0 := 486139940300919495525094275113741609195, pe := [(5, 1), (7, 1), (23, 1), (593, 1), (36269, 1), (101167252847, 1), (277546139560158901, 1)], hprime := hprime_2426, heq := rfl },
  { C := 125067215, D := 65691648, P := 122845718353, Q := 116940096000, lo := 4548311, hi := 9096619, k := 3377952319105, N0 := 236051683492771883655714121159576000895, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (1187, 1), (1461752341490232313894812860713, 1)], hprime := hprime_2427, heq := rfl },
  { C := 125067215, D := 65691648, P := 176276786579, Q := 167802546240, lo := 4559180, hi := 9118356, k := 4835618699555, N0 := 486045921640072365460361960056075994845, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (47, 1), (1321, 1), (39103, 1), (66134633, 1), (197919288335783107, 1)], hprime := hprime_2428, heq := rfl },
  { C := 125067215, D := 65691648, P := 7784542109, Q := 7410312000, lo := 4563877, hi := 9127751, k := 213325495565, N0 := 947879646132779740270401022519624435, pe := [(5, 1), (7, 1), (13, 1), (67, 1), (733, 1), (42419253721622301231070903187, 1)], hprime := hprime_2429, heq := rfl },
  { C := 125067215, D := 65691648, P := 176266557653, Q := 167792808960, lo := 4570875, hi := 9141748, k := 4822965485765, N0 := 485989514807918989008261034565867077435, pe := [(5, 1), (7, 1), (23, 1), (40767507113, 1), (14808697557047598939698759, 1)], hprime := hprime_2430, heq := rfl },
  { C := 125067215, D := 65691648, P := 176263148011, Q := 167789563200, lo := 4574788, hi := 9149573, k := 4818747747835, N0 := 485970713257927013788683803326529180165, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (677, 1), (37121380381, 1), (143841750623911544807, 1)], hprime := hprime_2431, heq := rfl },
  { C := 125067215, D := 65691648, P := 3376737983, Q := 3214406400, lo := 4580621, hi := 9161239, k := 92196967055, N0 := 178353558563807443110044885397400945, pe := [(5, 1), (23, 1), (1550900509250499505304738133890443, 1)], hprime := hprime_2432, heq := rfl },
  { C := 125067215, D := 65691648, P := 176256328727, Q := 167783071680, lo := 4582633, hi := 9165263, k := 4810312271975, N0 := 485933111249031788746213956733950998425, pe := [(5, 2), (7, 1), (23, 1), (1297, 1), (1997, 1), (6062047494121, 1), (7689059691723853, 1)], hprime := hprime_2433, heq := rfl },
  { C := 125067215, D := 65691648, P := 84984009889, Q := 80898531840, lo := 4584603, hi := 9169203, k := 2318350455505, N0 := 112969573953123053904733346485186030895, pe := [(5, 1), (7, 1), (29, 1), (163, 1), (16069, 1), (937228988359, 1), (45339140269234241, 1)], hprime := hprime_2434, heq := rfl },
  { C := 125067215, D := 65691648, P := 28745748497, Q := 27363840000, lo := 4592645, hi := 9185287, k := 782806414145, N0 := 12925111424737341412658497667420785855, pe := [(5, 1), (7, 2), (101, 2), (5903, 1), (876097983233310941534599093, 1)], hprime := hprime_2435, heq := rfl },
  { C := 125067215, D := 65691648, P := 122811480893, Q := 116907504000, lo := 4630124, hi := 9260245, k := 3317339961005, N0 := 235920124326306374555060008921426118995, pe := [(5, 1), (7, 1), (17, 1), (7321, 1), (158761, 1), (341140899356231513183706241, 1)], hprime := hprime_2436, heq := rfl },
  { C := 125067215, D := 65691648, P := 84973675183, Q := 80888693760, lo := 4637008, hi := 9274013, k := 2291871007615, N0 := 112942099415815418890428367131641363585, pe := [(5, 1), (7, 1), (151, 1), (28949, 1), (55147, 1), (594218126659, 1), (22527319095353, 1)], hprime := hprime_2437, heq := rfl },
  { C := 125067215, D := 65691648, P := 176205184097, Q := 167734385280, lo := 4642360, hi := 9284718, k := 4747046203025, N0 := 485651142553588430286786282448763179375, pe := [(5, 4), (7, 1), (23, 1), (5581, 1), (2085353, 1), (414693203612543443489219, 1)], hprime := hprime_2438, heq := rfl },
  { C := 125067215, D := 65691648, P := 7783853851, Q := 7409656800, lo := 4646776, hi := 9293549, k := 209501217835, N0 := 947712039272979384878661393466334165, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (83, 1), (769110290041, 1), (758804383762494347, 1)], hprime := hprime_2439, heq := rfl },
  { C := 125067215, D := 65691648, P := 84970230281, Q := 80885414400, lo := 4654746, hi := 9309490, k := 2283044524985, N0 := 112932941979235325470827294955897171015, pe := [(5, 1), (7, 1), (127, 1), (137, 1), (25523, 1), (7266020001228327863348294777, 1)], hprime := hprime_2440, heq := rfl },
  { C := 125067215, D := 65691648, P := 176191545529, Q := 167721402240, lo := 4658557, hi := 9317112, k := 4730175251305, N0 := 485575964721927389722277370529949523095, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (342922367, 1), (20266733171, 1), (1846646983500601, 1)], hprime := hprime_2441, heq := rfl },
  { C := 125067215, D := 65691648, P := 10300465793, Q := 9805286400, lo := 4675662, hi := 9351321, k := 275522697905, N0 := 1659589885875684318977371789319030095, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (571, 1), (126943, 1), (6717401, 1), (325698235905726011, 1)], hprime := hprime_2442, heq := rfl },
  { C := 125067215, D := 65691648, P := 65333460271, Q := 62192652480, lo := 4676140, hi := 9352276, k := 1747397858815, N0 := 66766463323558676167621644533499472385, pe := [(5, 1), (7, 1), (25653031, 1), (74362099270685096674064022781, 1)], hprime := hprime_2443, heq := rfl },
  { C := 125067215, D := 65691648, P := 121120150369, Q := 115297459200, lo := 46885342, hi := 93770681, k := 323089470865, N0 := 229466752857297883039268363529227201135, pe := [(5, 1), (7, 1), (163, 1), (3575013429571699, 1), (11250878734187257453, 1)], hprime := hprime_2444, heq := rfl },
  { C := 125067215, D := 65691648, P := 176164268393, Q := 167695436160, lo := 4691301, hi := 9382599, k := 4696433347865, N0 := 485425626516024914940213400869884015335, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (2402443030442329637673966993491297, 1)], hprime := hprime_2445, heq := rfl },
  { C := 125067215, D := 65691648, P := 120955810561, Q := 115141017600, lo := 470529857, hi := 941059711, k := 32150151985, N0 := 228844474818681694672712678793112952015, pe := [(5, 1), (7, 1), (23, 1), (284278850706436887792189663097034723, 1)], hprime := hprime_2446, heq := rfl },
  { C := 125067215, D := 65691648, P := 63207821, Q := 60169200, lo := 4719554, hi := 9439106, k := 1674994685, N0 := 62492613545015894619618013453315, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (37951, 1), (27210869931734159151071, 1)], hprime := hprime_2447, heq := rfl },
  { C := 125067215, D := 65691648, P := 176140400899, Q := 167672715840, lo := 4720340, hi := 9440676, k := 4666909182355, N0 := 485294099679912943947888205424034920045, pe := [(5, 1), (7, 1), (23, 1), (602849813266972601177500876303148969, 1)], hprime := hprime_2448, heq := rfl },
  { C := 125067215, D := 65691648, P := 172737578183, Q := 164433447360, lo := 47210426, hi := 94420849, k := 457606728215, N0 := 466724522606730016397339225651850474985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (13240609861, 1), (3368320421602056003897589, 1)], hprime := hprime_2449, heq := rfl },
  { C := 125067215, D := 65691648, P := 122773819687, Q := 116871652800, lo := 4723642, hi := 9447281, k := 3250666367095, N0 := 235775451598533236966626394407748736905, pe := [(5, 1), (7, 1), (367, 1), (57575400154897, 1), (318806752726948289917, 1)], hprime := hprime_2450, heq := rfl },
  { C := 125067215, D := 65691648, P := 6565255093, Q := 6249640320, lo := 4724115, hi := 9448226, k := 173810018725, N0 := 674202347896542343945118070228227675, pe := [(5, 2), (7, 1), (101, 1), (857, 1), (1013, 1), (43938028968980150818200661, 1)], hprime := hprime_2451, heq := rfl },
  { C := 125067215, D := 65691648, P := 12755082733, Q := 12141901296, lo := 4727147, hi := 9454291, k := 337464253021, N0 := 2544799728918062298964933982062126499, pe := [(7, 1), (17, 1), (23, 1), (29, 1), (613, 1), (52302246115719519001070851651, 1)], hprime := hprime_2452, heq := rfl },
  { C := 125067215, D := 65691648, P := 176119943047, Q := 167653241280, lo := 4745524, hi := 9491045, k := 4641602754775, N0 := 485181376575970398968509472989718947625, pe := [(5, 3), (7, 1), (23, 1), (173743, 1), (138758921986249312113064112147, 1)], hprime := hprime_2453, heq := rfl },
  { C := 125067215, D := 65691648, P := 122763548449, Q := 116861875200, lo := 4749817, hi := 9499630, k := 3232482659665, N0 := 235736003101020367155651028440070812335, pe := [(5, 1), (7, 1), (586890272957649169, 1), (11476275352753882549, 1)], hprime := hprime_2454, heq := rfl },
  { C := 125067215, D := 65691648, P := 1996659697, Q := 1900673280, lo := 4752979, hi := 9505955, k := 52538997025, N0 := 62358427200375371227001913128945375, pe := [(5, 3), (197, 1), (7092542957, 1), (357040053492694346347, 1)], hprime := hprime_2455, heq := rfl },
  { C := 125067215, D := 65691648, P := 122760124703, Q := 116858616000, lo := 4758607, hi := 9517211, k := 3226421423855, N0 := 235722854335275192758439082363369296145, pe := [(5, 1), (7, 1), (33863, 1), (180337, 1), (59528826737, 1), (18526613975845901, 1)], hprime := hprime_2456, heq := rfl },
  { C := 125067215, D := 65691648, P := 65323062097, Q := 62182753920, lo := 4770330, hi := 9540658, k := 1712622670465, N0 := 66745212244557845014984659914263883135, pe := [(5, 1), (7, 1), (47, 1), (146323, 1), (277294732264604369622564245081, 1)], hprime := hprime_2457, heq := rfl },
  { C := 125067215, D := 65691648, P := 122753277211, Q := 116852097600, lo := 4776287, hi := 9552572, k := 3214298952235, N0 := 235696557903923517273684954078752951765, pe := [(5, 1), (7, 1), (17, 1), (19, 1), (37, 1), (22397, 1), (582340939, 1), (3725211923, 1), (11597457581, 1)], hprime := hprime_2458, heq := rfl },
  { C := 125067215, D := 65691648, P := 10298771591, Q := 9803673600, lo := 4776376, hi := 9552749, k := 269668696535, N0 := 1659043990600008839462604145241767465, pe := [(5, 1), (7, 1), (97, 1), (26431, 1), (103703, 1), (186226061869, 1), (957354424951, 1)], hprime := hprime_2459, heq := rfl },
  { C := 125067215, D := 65691648, P := 176092665911, Q := 167627275200, lo := 4779534, hi := 9559064, k := 4607860851335, N0 := 485031099471036546400783992951119756665, pe := [(5, 1), (7, 1), (23, 1), (1637, 1), (368065427570534302940755884268769, 1)], hprime := hprime_2460, heq := rfl },
  { C := 125067215, D := 65691648, P := 176089256269, Q := 167624029440, lo := 4783820, hi := 9567637, k := 4603643113405, N0 := 485012316469552902924845231775441276995, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (27733, 1), (4896788119, 1), (152985660048601069873, 1)], hprime := hprime_2461, heq := rfl },
  { C := 125067215, D := 65691648, P := 6737517823, Q := 6413621760, lo := 4787998, hi := 9575993, k := 175990648015, N0 := 710046683007434129497738071886779185, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (23, 2), (47, 1), (3303454849323554522381205731, 1)], hprime := hprime_2462, heq := rfl },
  { C := 125067215, D := 65691648, P := 65319596039, Q := 62179454400, lo := 4802583, hi := 9605163, k := 1701030941015, N0 := 66738129303232754686876380802470882985, pe := [(5, 1), (7, 1), (67, 1), (2224801, 1), (343430393, 1), (37247856379736672041, 1)], hprime := hprime_2463, heq := rfl },
  { C := 125067215, D := 65691648, P := 122739582227, Q := 116839060800, lo := 4812051, hi := 9624099, k := 3190054008995, N0 := 235643969441774859542855752984667015005, pe := [(5, 1), (7, 1), (82009, 1), (82096902061890370758211469119127, 1)], hprime := hprime_2464, heq := rfl },
  { C := 125067215, D := 65691648, P := 50004693593, Q := 47600784000, lo := 48293329, hi := 96586655, k := 129499210505, N0 := 39111863452287342077409628874604469495, pe := [(5, 1), (7, 1), (97, 1), (2857, 1), (3436866187, 1), (1173264325578550316159, 1)], hprime := hprime_2465, heq := rfl },
  { C := 125067215, D := 65691648, P := 14162441687, Q := 13481603520, lo := 4833825, hi := 9667648, k := 366429810215, N0 := 3137352502892061476990256867988263385, pe := [(5, 1), (7, 1), (19, 1), (4717823312619641318782341154869569, 1)], hprime := hprime_2466, heq := rfl },
  { C := 125067215, D := 65691648, P := 122729310989, Q := 116829283200, lo := 4839233, hi := 9678462, k := 3171870301565, N0 := 235604531945648722828578025704855970435, pe := [(5, 1), (7, 1), (61, 1), (8861, 1), (124769, 1), (310223, 1), (301314847, 1), (1067829230089, 1)], hprime := hprime_2467, heq := rfl },
  { C := 125067215, D := 65691648, P := 14798456237, Q := 14087040000, lo := 48421319, hi := 96842634, k := 38222870045, N0 := 3425467032564036333154605112804329955, pe := [(5, 1), (23, 1), (127, 1), (2851, 1), (82266119771161727025265346821, 1)], hprime := hprime_2468, heq := rfl },
  { C := 125067215, D := 65691648, P := 17378329987, Q := 16542892800, lo := 4844838, hi := 9689672, k := 448613592595, N0 := 4723926446487825037206787445142311405, pe := [(5, 1), (7, 1), (61, 1), (3137, 1), (4594691, 1), (81652321, 1), (1880034785074729, 1)], hprime := hprime_2469, heq := rfl },
  { C := 125067215, D := 65691648, P := 10297642123, Q := 9802598400, lo := 4845984, hi := 9691964, k := 265766028955, N0 := 1658680110303160771112737643740019045, pe := [(5, 1), (7, 1), (131, 1), (2574179, 1), (140535018086730209597761663, 1)], hprime := hprime_2470, heq := rfl },
  { C := 125067215, D := 65691648, P := 84928891457, Q := 80846062080, lo := 4878826, hi := 9757650, k := 2177126733425, N0 := 112823081698649816257137345589024024975, pe := [(5, 2), (7, 2), (92100474856040666332357016807366551, 1)], hprime := hprime_2471, heq := rfl },
  { C := 125067215, D := 65691648, P := 10297077389, Q := 9802060800, lo := 4881560, hi := 9763116, k := 263814695165, N0 := 1658498185120817412335797971354072835, pe := [(5, 1), (7, 1), (59, 1), (659, 1), (9403, 1), (18553, 1), (1991884759, 1), (3507233984621, 1)], hprime := hprime_2472, heq := rfl },
  { C := 125067215, D := 65691648, P := 176000605577, Q := 167539639680, lo := 4898087, hi := 9796170, k := 4493981927225, N0 := 484524086088359043962537499881221503175, pe := [(5, 2), (7, 1), (23, 1), (71, 1), (461, 1), (7836529, 1), (469317195890548048436093, 1)], hprime := hprime_2473, heq := rfl },
  { C := 125067215, D := 65691648, P := 175990376651, Q := 167529902400, lo := 4911631, hi := 9823259, k := 4481328713435, N0 := 484467767634392424641890461164919222565, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (37, 1), (560879136842072119895909722163921, 1)], hprime := hprime_2474, heq := rfl },
  { C := 125067215, D := 65691648, P := 7781789077, Q := 7407691200, lo := 4914684, hi := 9829366, k := 198028384645, N0 := 947209307611649788199439361921951355, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (83, 1), (1693, 1), (68271552042196630709226947, 1)], hprime := hprime_2475, heq := rfl },
  { C := 125067215, D := 65691648, P := 50266763543, Q := 47850264000, lo := 4929205, hi := 9858407, k := 1275403601255, N0 := 39522908221680881392153272665301678745, pe := [(5, 1), (7, 1), (38713177, 1), (128132551, 1), (227647331421150568541, 1)], hprime := hprime_2476, heq := rfl },
  { C := 125067215, D := 65691648, P := 122691649783, Q := 116793432000, lo := 4941622, hi := 9883241, k := 3105196707655, N0 := 235459956030078836491083631644407132345, pe := [(5, 1), (7, 1), (6727427315145109614030960904125918067, 1)], hprime := hprime_2477, heq := rfl },
  { C := 125067215, D := 65691648, P := 175966509157, Q := 167507182080, lo := 4943534, hi := 9887065, k := 4451804547925, N0 := 484336370637838775855034556164686050475, pe := [(5, 2), (7, 1), (23, 1), (446141, 1), (144499335557, 1), (1866565403025409267, 1)], hprime := hprime_2478, heq := rfl },
  { C := 125067215, D := 65691648, P := 84911666947, Q := 80829665280, lo := 4978761, hi := 9957519, k := 2132994320275, N0 := 112777322360341283602904020039204182125, pe := [(5, 3), (7, 1), (13, 1), (701, 1), (574969, 1), (24598460403089301717831383, 1)], hprime := hprime_2479, heq := rfl },
  { C := 125067215, D := 65691648, P := 122677954799, Q := 116780395200, lo := 4979953, hi := 9959903, k := 3080951764415, N0 := 235407393971258338192328763401201707585, pe := [(5, 1), (7, 1), (59, 1), (61, 1), (1433, 1), (4671344299, 1), (10449482893, 1), (26716978499, 1)], hprime := hprime_2480, heq := rfl },
  { C := 125067215, D := 65691648, P := 12751218581, Q := 12138222768, lo := 4998305, hi := 9996606, k := 319060161413, N0 := 2543258039258910898895041959359171707, pe := [(7, 1), (17, 1), (23, 1), (284083, 1), (52033763, 1), (544595101, 1), (115428065759, 1)], hprime := hprime_2481, heq := rfl },
  { C := 125067215, D := 65691648, P := 10312278877, Q := 9816549120, lo := 500035, hi := 1000068, k := 2579281781965, N0 := 1663401639136503316674922866336291635, pe := [(5, 1), (7, 1), (19, 1), (43, 1), (317, 1), (183504940820597820941642073749, 1)], hprime := hprime_2482, heq := rfl },
  { C := 125067215, D := 65691648, P := 33704193049, Q := 32083914240, lo := 5000513, hi := 10001022, k := 842971746505, N0 := 17768669615038550684256771199446019895, pe := [(5, 1), (7, 1), (507676274715387162407336319984171997, 1)], hprime := hprime_2483, heq := rfl },
  { C := 125067215, D := 65691648, P := 140830656091, Q := 134060673600, lo := 500129, hi := 1000255, k := 35217624029035, N0 := 310228884759947821596639146868454434965, pe := [(5, 1), (7, 1), (39681308313991, 1), (223371728360770833033889, 1)], hprime := hprime_2484, heq := rfl },
  { C := 125067215, D := 65691648, P := 216033212299, Q := 205648107840, lo := 500213, hi := 1000424, k := 54014442963355, N0 := 730010107375888154457863636718282899045, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (53343814934299463241349187922417457, 1)], hprime := hprime_2485, heq := rfl },
  { C := 125067215, D := 65691648, P := 15510282329, Q := 14764675200, lo := 500293, hi := 1000583, k := 3877393715465, N0 := 3762939472360703411486982584904396535, pe := [(5, 1), (23, 1), (239, 1), (136908840180487662779224398213731, 1)], hprime := hprime_2486, heq := rfl },
  { C := 125067215, D := 65691648, P := 216022983373, Q := 205638370560, lo := 500307, hi := 1000611, k := 54001789749565, N0 := 729940978449196652663141479329908733635, pe := [(5, 1), (7, 1), (23, 1), (906758979439995841817567055068209607, 1)], hprime := hprime_2487, heq := rfl },
  { C := 125067215, D := 65691648, P := 93169097041, Q := 88690291200, lo := 500318, hi := 1000632, k := 23290073184385, N0 := 135778685282688726295642226191871903615, pe := [(5, 1), (7, 1), (197, 1), (347, 1), (56750259776720267284542834235171, 1)], hprime := hprime_2488, heq := rfl },
  { C := 125067215, D := 65691648, P := 140820384853, Q := 134050896000, lo := 500351, hi := 1000698, k := 35199440321605, N0 := 310183634131071916587329136919783998395, pe := [(5, 1), (7, 1), (14029, 1), (631719263425907388954164611915693, 1)], hprime := hprime_2489, heq := rfl },
  { C := 125067215, D := 65691648, P := 11017677973, Q := 10488038400, lo := 500398, hi := 1000793, k := 2753716611205, N0 := 1898750823341211543628367236275836795, pe := [(5, 1), (7, 1), (178037, 1), (633857953, 1), (480726119452428930917, 1)], hprime := hprime_2490, heq := rfl },
  { C := 125067215, D := 65691648, P := 2958324619, Q := 2816112640, lo := 500402, hi := 1000802, k := 739386195355, N0 := 136892445338539104630571246306067045, pe := [(5, 1), (23, 1), (251, 1), (4742506334264302949266282567333, 1)], hprime := hprime_2491, heq := rfl },
  { C := 125067215, D := 65691648, P := 216005935163, Q := 205622141760, lo := 500463, hi := 1000923, k := 53980701059915, N0 := 729825770845302318983168656256602543285, pe := [(5, 1), (7, 1), (23, 1), (709, 1), (733484357, 1), (1743356570983511719923449, 1)], hprime := hprime_2492, heq := rfl },
  { C := 125067215, D := 65691648, P := 215985477311, Q := 205602667200, lo := 500650, hi := 1001298, k := 53955394632335, N0 := 729687533722605097930732043315708855665, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (431, 1), (1783, 1), (28769252386902238844052209821, 1)], hprime := hprime_2493, heq := rfl },
  { C := 125067215, D := 65691648, P := 215971838743, Q := 205589684160, lo := 500775, hi := 1001547, k := 53938523680615, N0 := 729595382914731786540338407262430482585, pe := [(5, 1), (7, 1), (23, 1), (10906497347, 1), (83099976040094856672400951, 1)], hprime := hprime_2494, heq := rfl },
  { C := 125067215, D := 65691648, P := 93155317433, Q := 88677173760, lo := 501003, hi := 1002003, k := 23254767253865, N0 := 135738524842111065146943857784233117335, pe := [(5, 1), (7, 1), (263, 1), (90244132653950089, 1), (163403124663926083, 1)], hprime := hprime_2495, heq := rfl },
  { C := 125067215, D := 65691648, P := 140786147393, Q := 134018304000, lo := 501092, hi := 1002181, k := 35138827963505, N0 := 310032822537823488265807320914594116495, pe := [(5, 1), (7, 1), (31, 1), (5416721, 1), (124123996817, 1), (424996856275146971, 1)], hprime := hprime_2496, heq := rfl },
  { C := 125067215, D := 65691648, P := 140779299901, Q := 134011785600, lo := 501241, hi := 1002478, k := 35126705491885, N0 := 310002664619728495840182013188702892115, pe := [(5, 1), (7, 1), (367, 1), (282679, 1), (85376386951335687934224826873, 1)], hprime := hprime_2497, heq := rfl },
  { C := 125067215, D := 65691648, P := 215920694113, Q := 205540997760, lo := 501245, hi := 1002486, k := 53875257611665, N0 := 729249869211921325168881526652273191535, pe := [(5, 1), (7, 1), (23, 1), (5011, 1), (143723767563791, 1), (1257846030471603487, 1)], hprime := hprime_2498, heq := rfl },
  { C := 125067215, D := 65691648, P := 6726167629, Q := 6402816000, lo := 50134418, hi := 100268832, k := 16779352765, N0 := 707656238983843422142888090269607235, pe := [(5, 1), (7, 1), (2399, 1), (310131507817, 1), (27175538395428150887, 1)], hprime := hprime_2499, heq := rfl },
  { C := 125067215, D := 65691648, P := 215900236261, Q := 205521523200, lo := 501433, hi := 1002862, k := 53849951184085, N0 := 729111686643660373950675708016260143915, pe := [(5, 1), (7, 1), (23, 1), (905728803284050153975994668343180303, 1)], hprime := hprime_2500, heq := rfl },
  { C := 125067215, D := 65691648, P := 140769028663, Q := 134002008000, lo := 501464, hi := 1002924, k := 35108521784455, N0 := 309957430492932690475918461271832775545, pe := [(5, 1), (7, 1), (89, 1), (99504793095644523427261143265435883, 1)], hprime := hprime_2501, heq := rfl },
  { C := 125067215, D := 65691648, P := 8110088143, Q := 7720221600, lo := 501585, hi := 1003167, k := 2022208861855, N0 := 1028818991606648169020497456695970145, pe := [(5, 1), (7, 1), (13, 1), (1103, 1), (2687, 1), (2721156553, 1), (280369565632486543, 1)], hprime := hprime_2502, heq := rfl },
  { C := 125067215, D := 65691648, P := 215883188051, Q := 205505294400, lo := 501589, hi := 1003176, k := 53828862494435, N0 := 728996544505089564071779838108810721565, pe := [(5, 1), (7, 1), (23, 1), (53003, 1), (23889419, 1), (715193485751522316775969, 1)], hprime := hprime_2503, heq := rfl },
  { C := 125067215, D := 65691648, P := 140755333679, Q := 133988971200, lo := 501761, hi := 1003519, k := 35084276841215, N0 := 309897123457852092102025956770343830785, pe := [(5, 1), (7, 1), (16057, 1), (34403, 1), (304349, 1), (52664370661438266033269, 1)], hprime := hprime_2504, heq := rfl },
  { C := 125067215, D := 65691648, P := 215852501273, Q := 205476082560, lo := 501872, hi := 1003741, k := 53790902853065, N0 := 728789311568525339620144205883451630135, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (71, 1), (199, 1), (1489084229, 1), (642244838146527465781, 1)], hprime := hprime_2505, heq := rfl },
  { C := 125067215, D := 65691648, P := 6690163643, Q := 6368544000, lo := 5018814, hi := 10037625, k := 166716759755, N0 := 700100723348260591776571492670120245, pe := [(5, 1), (7, 1), (13, 1), (6691, 1), (9521, 1), (136898470279, 1), (176431830246631, 1)], hprime := hprime_2506, heq := rfl },
  { C := 125067215, D := 65691648, P := 215849091631, Q := 205472836800, lo := 501903, hi := 1003804, k := 53786685115135, N0 := 728766287505166079231103495446352196865, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (23111821, 1), (495828101537721680636755727, 1)], hprime := hprime_2507, heq := rfl },
  { C := 125067215, D := 65691648, P := 140748486187, Q := 133982452800, lo := 501910, hi := 1003818, k := 35072154369595, N0 := 309866972140589139534419232257172734405, pe := [(5, 1), (7, 1), (487, 1), (18179347148171847435284202537821809, 1)], hprime := hprime_2508, heq := rfl },
  { C := 125067215, D := 65691648, P := 13922744207, Q := 13253452800, lo := 501939, hi := 1003874, k := 3469117555295, N0 := 3032058050222266304208830029461388705, pe := [(5, 1), (7, 2), (12375747143764352262076857263107709, 1)], hprime := hprime_2509, heq := rfl },
  { C := 125067215, D := 65691648, P := 140745062441, Q := 133979193600, lo := 501985, hi := 1003967, k := 35066093133785, N0 := 309851897032026999905450751934980530215, pe := [(5, 1), (7, 1), (43, 1), (2347347883429, 1), (87708200651000908804667, 1)], hprime := hprime_2510, heq := rfl },
  { C := 125067215, D := 65691648, P := 215832043421, Q := 205456608000, lo := 502061, hi := 1004118, k := 53765596425485, N0 := 728651172643813404269323022691343094515, pe := [(5, 1), (7, 1), (23, 1), (97, 1), (341477, 1), (5465503, 1), (4999890108502744520789, 1)], hprime := hprime_2511, heq := rfl },
  { C := 125067215, D := 65691648, P := 25190852927, Q := 23979883200, lo := 502205, hi := 1004406, k := 6273456538895, N0 := 9925983927181632461752419592480357105, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (277, 1), (439, 1), (3469, 1), (17453427209, 1), (72268494241457, 1)], hprime := hprime_2512, heq := rfl },
  { C := 125067215, D := 65691648, P := 175908545243, Q := 167452004160, lo := 5022804, hi := 10045605, k := 4380103003115, N0 := 484017337840241812918652667133043160085, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (1068631, 1), (2397049, 1), (2923379, 1), (1130880944667907, 1)], hprime := hprime_2513, heq := rfl },
  { C := 125067215, D := 65691648, P := 215801356643, Q := 205427396160, lo := 502344, hi := 1004685, k := 53727636784115, N0 := 728443988806241822668495105340376579085, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (797, 1), (169531, 1), (393952550861600156374317463, 1)], hprime := hprime_2514, heq := rfl },
  { C := 125067215, D := 65691648, P := 140727943711, Q := 133962897600, lo := 502358, hi := 1004713, k := 35035786954735, N0 := 309776526989909668308957169667952949265, pe := [(5, 1), (7, 1), (103, 1), (431, 1), (1385369, 1), (3056589091, 1), (47082925846320457, 1)], hprime := hprime_2515, heq := rfl },
  { C := 125067215, D := 65691648, P := 45013220999, Q := 42849354240, lo := 502517, hi := 1005031, k := 11202998327255, N0 := 31693339575623236879540933463782959145, pe := [(5, 1), (7, 1), (227, 1), (4903, 1), (3843319687, 1), (211692610530973510801, 1)], hprime := hprime_2516, heq := rfl },
  { C := 125067215, D := 65691648, P := 215746802371, Q := 205375464000, lo := 502849, hi := 1005694, k := 53660152977235, N0 := 728075734723140704045997644678499182765, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (547, 1), (10061, 1), (128413, 1), (4522272974514175416961, 1)], hprime := hprime_2517, heq := rfl },
  { C := 125067215, D := 65691648, P := 140703977489, Q := 133940083200, lo := 502881, hi := 1005760, k := 34993358304065, N0 := 309671024332886830409242848657127967935, pe := [(5, 1), (7, 1), (47, 1), (127, 1), (141850909, 1), (25001188517, 1), (417963319225013, 1)], hprime := hprime_2518, heq := rfl },
  { C := 125067215, D := 65691648, P := 215739983087, Q := 205368972480, lo := 502912, hi := 1005821, k := 53651717501375, N0 := 728029709509285416598293157412350185025, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (28577088072305393, 1), (218256530165465453, 1)], hprime := hprime_2519, heq := rfl },
  { C := 125067215, D := 65691648, P := 215729754161, Q := 205359235200, lo := 503007, hi := 1006010, k := 53639064287585, N0 := 727960674416224298918447966228370720415, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (37, 1), (2490397061057, 1), (516521160518150942093, 1)], hprime := hprime_2520, heq := rfl },
  { C := 125067215, D := 65691648, P := 140697129997, Q := 133933564800, lo := 503031, hi := 1006059, k := 34981235832445, N0 := 309640884017010610938333762831823751555, pe := [(5, 1), (7, 1), (8846882400486017455380964652337821473, 1)], hprime := hprime_2521, heq := rfl },
  { C := 125067215, D := 65691648, P := 93113978609, Q := 88637821440, lo := 503072, hi := 1006141, k := 23148849462305, N0 := 135618079161455757788876957782310192095, pe := [(5, 1), (7, 1), (2939, 1), (4460653, 1), (9055763, 1), (32638220360155681577, 1)], hprime := hprime_2522, heq := rfl },
  { C := 125067215, D := 65691648, P := 140686858759, Q := 133923787200, lo := 503256, hi := 1006509, k := 34963052125015, N0 := 309595676293542965006144543765834146985, pe := [(5, 1), (7, 1), (2377, 1), (97501, 1), (3301582511, 1), (11560228952152016393, 1)], hprime := hprime_2523, heq := rfl },
  { C := 125067215, D := 65691648, P := 215688838457, Q := 205320286080, lo := 503386, hi := 1006769, k := 53588451432425, N0 := 727684566776641590099605678075381245975, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (2143, 1), (4679, 1), (6221, 1), (222945396703905948275279, 1)], hprime := hprime_2524, heq := rfl },
  { C := 125067215, D := 65691648, P := 8108711627, Q := 7718911200, lo := 503404, hi := 1006804, k := 2014560306395, N0 := 1028469773290791012617513439150029605, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (3617, 1), (369548467, 1), (99474393630315625937, 1)], hprime := hprime_2525, heq := rfl },
  { C := 125067215, D := 65691648, P := 215658151679, Q := 205291074240, lo := 503671, hi := 1007340, k := 53550491791055, N0 := 727477520416249408481039362372713943345, pe := [(5, 1), (7, 1), (23, 1), (43457, 1), (20795240884685451428063733519197, 1)], hprime := hprime_2526, heq := rfl },
  { C := 125067215, D := 65691648, P := 175898316317, Q := 167442266880, lo := 5037063, hi := 10074123, k := 4367449789325, N0 := 483961048845670779308490257341376425075, pe := [(5, 2), (7, 1), (23, 1), (173, 1), (695021791326852804808803730070551, 1)], hprime := hprime_2527, heq := rfl },
  { C := 125067215, D := 65691648, P := 140666316283, Q := 133904232000, lo := 503706, hi := 1007410, k := 34926684710155, N0 := 309505270747855732928793980452935129845, pe := [(5, 1), (7, 1), (4651, 1), (15259, 1), (928703, 1), (2844833, 1), (47162190351432337, 1)], hprime := hprime_2528, heq := rfl },
  { C := 125067215, D := 65691648, P := 215647922753, Q := 205281336960, lo := 503766, hi := 1007530, k := 53537838577265, N0 := 727408511509317700321624952455077185935, pe := [(5, 1), (7, 1), (23, 1), (903613057775549938287732860192642467, 1)], hprime := hprime_2529, heq := rfl },
  { C := 125067215, D := 65691648, P := 215644513111, Q := 205278091200, lo := 503798, hi := 1007593, k := 53533620839335, N0 := 727385509267732947866276559739930008665, pe := [(5, 1), (7, 1), (13, 3), (23, 1), (5119, 1), (18979, 1), (14803199, 1), (237976709, 1), (1201683839, 1)], hprime := hprime_2530, heq := rfl },
  { C := 125067215, D := 65691648, P := 215637693827, Q := 205271599680, lo := 503862, hi := 1007720, k := 53525185363475, N0 := 727339505875652168352264390195733266925, pe := [(5, 2), (7, 1), (23, 1), (311, 1), (14561, 1), (1379468094553, 1), (28927309441410539, 1)], hprime := hprime_2531, heq := rfl },
  { C := 125067215, D := 65691648, P := 93096754099, Q := 88621424640, lo := 503940, hi := 1007877, k := 23104717049155, N0 := 135567909239784809241153236134552941245, pe := [(5, 1), (7, 1), (521, 1), (41441471, 1), (3969059237443, 1), (45198954297139, 1)], hprime := hprime_2532, heq := rfl },
  { C := 125067215, D := 65691648, P := 215627464901, Q := 205261862400, lo := 503957, hi := 1007911, k := 53512532149685, N0 := 727270503515252812572957675594682186315, pe := [(5, 1), (7, 1), (17, 1), (23, 2), (1367, 1), (13567, 1), (130987, 1), (3021694289, 1), (314769234019, 1)], hprime := hprime_2533, heq := rfl },
  { C := 125067215, D := 65691648, P := 32523370909, Q := 30959913600, lo := 504002, hi := 1008001, k := 8070642577165, N0 := 16545462967720408432832367239349358835, pe := [(5, 1), (7, 1), (23, 1), (2393467, 1), (8587279518053322738395220341, 1)], hprime := hprime_2534, heq := rfl },
  { C := 125067215, D := 65691648, P := 140652621299, Q := 133891195200, lo := 504007, hi := 1008012, k := 34902439766915, N0 := 309445007718322066941692030702913705085, pe := [(5, 1), (7, 1), (163, 1), (223, 1), (607, 1), (17383, 1), (1181839, 1), (1245525163, 1), (15660251207, 1)], hprime := hprime_2535, heq := rfl },
  { C := 125067215, D := 65691648, P := 18778381177, Q := 17875670400, lo := 504055, hi := 1008107, k := 4659345826345, N0 := 5515744246099087872367003211925085655, pe := [(5, 1), (7, 1), (21211, 1), (7429762516886908911638844012103, 1)], hprime := hprime_2536, heq := rfl },
  { C := 125067215, D := 65691648, P := 215613826333, Q := 205248879360, lo := 504084, hi := 1008165, k := 53495661197965, N0 := 727178505459801056718410263595069605235, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (53, 1), (1773460889, 1), (6487249319, 1), (31520218612667, 1)], hprime := hprime_2537, heq := rfl },
  { C := 125067215, D := 65691648, P := 215593368481, Q := 205229404800, lo := 504275, hi := 1008546, k := 53470354770385, N0 := 727040519287510676903435304456626861615, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (10147819377311894436505482649963387, 1)], hprime := hprime_2538, heq := rfl },
  { C := 125067215, D := 65691648, P := 8108023369, Q := 7718256000, lo := 504318, hi := 1008634, k := 2010736028665, N0 := 1028295186362380301790020644280931335, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (44563, 1), (2669183214983234857256032921, 1)], hprime := hprime_2539, heq := rfl },
  { C := 125067215, D := 65691648, P := 24580121519, Q := 23398468800, lo := 5043305, hi := 10086608, k := 609554265215, N0 := 9450506725058756003333824517042342785, pe := [(5, 1), (7, 1), (3019, 1), (10679419, 1), (509249592757, 1), (16445444697863, 1)], hprime := hprime_2540, heq := rfl },
  { C := 125067215, D := 65691648, P := 215586549197, Q := 205222913280, lo := 504338, hi := 1008673, k := 53461919294525, N0 := 726994526806317151356269293773406247875, pe := [(5, 3), (7, 1), (23, 1), (2473, 1), (263288387, 1), (55480380637696011943853, 1)], hprime := hprime_2541, heq := rfl },
  { C := 125067215, D := 65691648, P := 14859688589, Q := 14145331200, lo := 5043666, hi := 10087329, k := 368474125565, N0 := 3453873764250059973167034034391026435, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (107, 1), (58197935721789208322727504229, 1)], hprime := hprime_2542, heq := rfl },
  { C := 125067215, D := 65691648, P := 140635502569, Q := 133874899200, lo := 504384, hi := 1008765, k := 34872133587865, N0 := 309369687182445034280337822531287084135, pe := [(5, 1), (7, 1), (583501, 1), (865182661599743, 1), (17508958027880927, 1)], hprime := hprime_2543, heq := rfl },
  { C := 125067215, D := 65691648, P := 6525640483, Q := 6211941120, lo := 504540, hi := 1009078, k := 1617603466675, N0 := 666091828722869991245290357897947725, pe := [(5, 2), (7, 1), (29, 1), (67, 1), (2702317, 1), (40830739, 1), (17754143386391443, 1)], hprime := hprime_2544, heq := rfl },
  { C := 125067215, D := 65691648, P := 215562681703, Q := 205200192960, lo := 504561, hi := 1009119, k := 53432395129015, N0 := 726833564578571428606376723186159034185, pe := [(5, 1), (7, 1), (23, 1), (3091583683, 1), (14026442329063, 1), (20821430191073, 1)], hprime := hprime_2545, heq := rfl },
  { C := 125067215, D := 65691648, P := 34881803003, Q := 33204971520, lo := 504571, hi := 1009139, k := 8646119883275, N0 := 19032054338236207580924222733358235125, pe := [(5, 3), (7, 1), (19, 1), (29, 1), (43, 1), (73, 1), (463, 1), (27161497505016598301062669, 1)], hprime := hprime_2546, heq := rfl },
  { C := 125067215, D := 65691648, P := 52978313959, Q := 50431550400, lo := 504571, hi := 1009139, k := 13131694364215, N0 := 43901977646232093703372664349671139785, pe := [(5, 1), (7, 4), (83, 1), (1249, 1), (9931, 1), (223429, 1), (4162661, 1), (3819247661389, 1)], hprime := hprime_2547, heq := rfl },
  { C := 125067215, D := 65691648, P := 230260469, Q := 219191040, lo := 5046583, hi := 10093163, k := 5706444005, N0 := 829327017740926814645144474522395, pe := [(5, 1), (1933, 1), (4263827, 1), (20124466697083181007769, 1)], hprime := hprime_2548, heq := rfl },
  { C := 125067215, D := 65691648, P := 11010336431, Q := 10481049600, lo := 504714, hi := 1009425, k := 2728349271935, N0 := 1896221199015479852394776637780392065, pe := [(5, 1), (7, 1), (47, 1), (133213, 1), (1098397, 1), (7878021256663818868477, 1)], hprime := hprime_2549, heq := rfl },
  { C := 125067215, D := 65691648, P := 215545633493, Q := 205183964160, lo := 504720, hi := 1009438, k := 53411306439365, N0 := 726718602469640309180442474484815723835, pe := [(5, 1), (7, 1), (23, 1), (6045010624334509, 1), (149339030816340449083, 1)], hprime := hprime_2550, heq := rfl },
  { C := 125067215, D := 65691648, P := 140614960093, Q := 133855344000, lo := 504837, hi := 1009670, k := 34835766173005, N0 := 309279314640918001493080175281988706995, pe := [(5, 1), (7, 1), (37, 1), (1899252422843, 1), (125747227024169386481927, 1)], hprime := hprime_2551, heq := rfl },
  { C := 125067215, D := 65691648, P := 45002674733, Q := 42839314560, lo := 504838, hi := 1009674, k := 11148866411165, N0 := 31678489993606055990955586980216776035, pe := [(5, 1), (7, 1), (17, 1), (7681, 1), (6931540118880278848266996699313, 1)], hprime := hprime_2552, heq := rfl },
  { C := 125067215, D := 65691648, P := 13380109319, Q := 12736903200, lo := 504904, hi := 1009806, k := 3314326070615, N0 := 2800316644668677808468418782455241385, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (29, 1), (331, 1), (21317503765586635775019789979, 1)], hprime := hprime_2553, heq := rfl },
  { C := 125067215, D := 65691648, P := 215525175641, Q := 205164489600, lo := 504912, hi := 1009820, k := 53386000011785, N0 := 726580659940898945232852150790277492215, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (5639, 1), (299977, 1), (12408790307228100658602047, 1)], hprime := hprime_2554, heq := rfl },
  { C := 125067215, D := 65691648, P := 140611536347, Q := 133852084800, lo := 504912, hi := 1009822, k := 34829704937195, N0 := 309264253834158614889818625254023446805, pe := [(5, 1), (7, 1), (1933, 1), (21089, 1), (216757353565478612671945622179, 1)], hprime := hprime_2555, heq := rfl },
  { C := 125067215, D := 65691648, P := 93076084687, Q := 88601748480, lo := 504985, hi := 1009968, k := 23051758153375, N0 := 135507717585400122139144465701960733025, pe := [(5, 2), (7, 1), (19, 1), (29, 1), (5923, 1), (237264438323798788521738012211, 1)], hprime := hprime_2556, heq := rfl },
  { C := 125067215, D := 65691648, P := 7303899203, Q := 6952787520, lo := 505019, hi := 1010035, k := 1808805336275, N0 := 834444315264776842612129454110862125, pe := [(5, 3), (7, 1), (1439, 1), (6091, 1), (16901, 1), (75577, 1), (34041493, 1), (2502241739, 1)], hprime := hprime_2557, heq := rfl },
  { C := 125067215, D := 65691648, P := 175888087391, Q := 167432529600, lo := 5051405, hi := 10102806, k := 4354796575535, N0 := 483904763124365921888381695208002528465, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (31638101544580969067563366800130927, 1)], hprime := hprime_2558, heq := rfl },
  { C := 125067215, D := 65691648, P := 69991842223, Q := 66627207360, lo := 505216, hi := 1010428, k := 17326682239615, N0 := 76627148892040264792778585691456179585, pe := [(5, 1), (7, 1), (2189347111201150422650816734041605131, 1)], hprime := hprime_2559, heq := rfl },
  { C := 125067215, D := 65691648, P := 140594417617, Q := 133835788800, lo := 505290, hi := 1010578, k := 34799398758145, N0 := 309188955301055048421859694458130585855, pe := [(5, 1), (7, 1), (103, 1), (55609, 1), (294509531, 1), (5236899786903180160769, 1)], hprime := hprime_2560, heq := rfl },
  { C := 125067215, D := 65691648, P := 215484259937, Q := 205125540480, lo := 505295, hi := 1010587, k := 53335387156625, N0 := 726304814162610331618317675300715089775, pe := [(5, 2), (7, 1), (23, 1), (319944009613, 1), (563999936277778345045187, 1)], hprime := hprime_2561, heq := rfl },
  { C := 125067215, D := 65691648, P := 44999159311, Q := 42835968000, lo := 505617, hi := 1011232, k := 11130822439135, N0 := 31673540906183264578705383599448280865, pe := [(5, 1), (7, 2), (9001, 1), (14362821775441397476790734634677, 1)], hprime := hprime_2562, heq := rfl },
  { C := 125067215, D := 65691648, P := 52971325427, Q := 50424897600, lo := 505681, hi := 1011359, k := 13101136913795, N0 := 43890395729968431634367480351327214205, pe := [(5, 1), (7, 1), (1333411, 1), (5694050651, 1), (165164266379469784783, 1)], hprime := hprime_2563, heq := rfl },
  { C := 125067215, D := 65691648, P := 28726567057, Q := 27345628800, lo := 505695, hi := 1011387, k := 7104606788545, N0 := 12907890578359731344868118185659835455, pe := [(5, 1), (7, 1), (17, 1), (21693933745142405621627089387663589, 1)], hprime := hprime_2564, heq := rfl },
  { C := 125067215, D := 65691648, P := 42851236469, Q := 40791219840, lo := 50580513, hi := 101161022, k := 105955528805, N0 := 28721934183421789516050247974495645595, pe := [(5, 1), (7, 1), (17, 1), (223, 1), (15683, 1), (439459, 1), (31408294056875873457071, 1)], hprime := hprime_2565, heq := rfl },
  { C := 125067215, D := 65691648, P := 122650564831, Q := 116754321600, lo := 5058454, hi := 10116905, k := 3032461877935, N0 := 235302287455836114549535248815377866065, pe := [(5, 1), (7, 1), (110829343, 1), (60660131304199599030513903013, 1)], hprime := hprime_2566, heq := rfl },
  { C := 125067215, D := 65691648, P := 215419476739, Q := 205063871040, lo := 505903, hi := 1011803, k := 53255250135955, N0 := 725868165455529903169844548594156942445, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (593, 1), (8789437312156345545138773896541, 1)], hprime := hprime_2567, heq := rfl },
  { C := 125067215, D := 65691648, P := 215402428529, Q := 205047642240, lo := 506063, hi := 1012124, k := 53234161446305, N0 := 725753279722809561511833411919646528095, pe := [(5, 1), (7, 1), (23, 1), (12547, 1), (196530937, 1), (301928771, 1), (1210926559571891, 1)], hprime := hprime_2568, heq := rfl },
  { C := 125067215, D := 65691648, P := 8106646853, Q := 7716945600, lo := 506158, hi := 1012313, k := 2003087473205, N0 := 1027946056964594614883033482350478795, pe := [(5, 1), (7, 1), (13, 1), (47, 1), (151, 1), (347, 1), (614633, 1), (1492583973984356914567, 1)], hprime := hprime_2569, heq := rfl },
  { C := 125067215, D := 65691648, P := 215388789961, Q := 205034659200, lo := 506192, hi := 1012381, k := 53217290494585, N0 := 725661377683165640565532197896623873415, pe := [(5, 1), (7, 1), (23, 1), (1723, 1), (310643, 1), (1684190756526354688995392827, 1)], hprime := hprime_2570, heq := rfl },
  { C := 125067215, D := 65691648, P := 13378177243, Q := 12735063936, lo := 506237, hi := 1012471, k := 3305124024811, N0 := 2799507961948783763305348917580901909, pe := [(7, 1), (17, 1), (23, 1), (1151, 1), (888651720287321048306185727707, 1)], hprime := hprime_2571, heq := rfl },
  { C := 125067215, D := 65691648, P := 215381970677, Q := 205028167680, lo := 506256, hi := 1012509, k := 53208855018725, N0 := 725615428845521130885750822657307771675, pe := [(5, 2), (7, 1), (23, 1), (35141801, 1), (5129991066166798368974530747, 1)], hprime := hprime_2572, heq := rfl },
  { C := 125067215, D := 65691648, P := 2078487251, Q := 1978566720, lo := 50633815, hi := 101267626, k := 5133933155, N0 := 67574321959453425472620378486367645, pe := [(5, 1), (13, 1), (23, 1), (43, 1), (107, 2), (151, 1), (169313914243, 1), (3591161164021, 1)], hprime := hprime_2573, heq := rfl },
  { C := 125067215, D := 65691648, P := 215358103183, Q := 205005447360, lo := 506481, hi := 1012959, k := 53179330853215, N0 := 725454619370196963671704476123726349985, pe := [(5, 1), (7, 1), (23, 1), (603389, 1), (1998517, 1), (747324352738025346174829, 1)], hprime := hprime_2574, heq := rfl },
  { C := 125067215, D := 65691648, P := 215347874257, Q := 204995710080, lo := 506577, hi := 1013152, k := 53166677639425, N0 := 725385706479073090420536264182679518975, pe := [(5, 2), (7, 1), (23, 1), (188410284743, 1), (753426252077, 1), (1269573224629, 1)], hprime := hprime_2575, heq := rfl },
  { C := 125067215, D := 65691648, P := 215337645331, Q := 204985972800, lo := 506674, hi := 1013345, k := 53154024425635, N0 := 725316796861215393359421899899925526365, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (53000862028587167947345407373030729, 1)], hprime := hprime_2576, heq := rfl },
  { C := 125067215, D := 65691648, P := 215330826047, Q := 204979481280, lo := 506738, hi := 1013474, k := 53145588949775, N0 := 725270858934458137646486683521585552625, pe := [(5, 3), (7, 1), (23, 1), (32217827419, 1), (1118582674146588225408319, 1)], hprime := hprime_2577, heq := rfl },
  { C := 125067215, D := 65691648, P := 10294253719, Q := 9799372800, lo := 5067638, hi := 10135272, k := 254058026215, N0 := 1657588708869907372431035393073621785, pe := [(5, 1), (7, 1), (1872589, 1), (25291015485129447937451233759, 1)], hprime := hprime_2578, heq := rfl },
  { C := 125067215, D := 65691648, P := 93034745863, Q := 88562396160, lo := 507091, hi := 1014179, k := 22945840361815, N0 := 135387374372843133534158655710393929385, pe := [(5, 1), (7, 1), (41268522437, 1), (93732716073663838705283303, 1)], hprime := hprime_2579, heq := rfl },
  { C := 125067215, D := 65691648, P := 93031300961, Q := 88559116800, lo := 507267, hi := 1014532, k := 22937013879185, N0 := 135377348184994685468870081272934792815, pe := [(5, 1), (7, 2), (552560604836713001913755433767080787, 1)], hprime := hprime_2580, heq := rfl },
  { C := 125067215, D := 65691648, P := 215269452491, Q := 204921057600, lo := 507319, hi := 1014634, k := 53069669667035, N0 := 724857483058966360031146689282382556965, pe := [(5, 1), (7, 1), (23, 1), (171049, 1), (5264246375799447537851993152537, 1)], hprime := hprime_2581, heq := rfl },
  { C := 125067215, D := 65691648, P := 52960842629, Q := 50414918400, lo := 507356, hi := 1014709, k := 13055300738165, N0 := 43873025720445614689416375216106365835, pe := [(5, 1), (7, 1), (149, 1), (5631715164139, 1), (1493834869475009761471, 1)], hprime := hprime_2582, heq := rfl },
  { C := 125067215, D := 65691648, P := 20818549459, Q := 19817763840, lo := 507403, hi := 1014804, k := 5131471929955, N0 := 6779360790558398650508395953150508445, pe := [(5, 1), (7, 1), (233, 1), (102359, 1), (8098689479131, 1), (1002822339368611, 1)], hprime := hprime_2583, heq := rfl },
  { C := 125067215, D := 65691648, P := 11005818559, Q := 10476748800, lo := 507410, hi := 1014817, k := 2712738601615, N0 := 1894665345223239710846361273296086385, pe := [(5, 1), (7, 1), (337, 1), (1061, 1), (19810416167, 1), (7642326420963231769, 1)], hprime := hprime_2584, heq := rfl },
  { C := 125067215, D := 65691648, P := 140498552729, Q := 133744531200, lo := 507421, hi := 1014838, k := 34629684155465, N0 := 308767452937030765890433317794280516535, pe := [(5, 1), (7, 1), (409, 1), (720476365649, 1), (29937837311994996495061, 1)], hprime := hprime_2585, heq := rfl },
  { C := 125067215, D := 65691648, P := 215245584997, Q := 204898337280, lo := 507545, hi := 1015086, k := 53040145501525, N0 := 724696757597474048361815765978317320875, pe := [(5, 3), (7, 1), (13, 1), (23, 1), (29, 1), (670623500817547, 1), (142429618339042813, 1)], hprime := hprime_2586, heq := rfl },
  { C := 125067215, D := 65691648, P := 140488281491, Q := 133734753600, lo := 507650, hi := 1015297, k := 34611500448035, N0 := 308722309021606171919090403117918815965, pe := [(5, 1), (7, 1), (37, 1), (2143, 1), (2749, 1), (151624051753, 1), (266890574576301737, 1)], hprime := hprime_2587, heq := rfl },
  { C := 125067215, D := 65691648, P := 215218307861, Q := 204872371200, lo := 507803, hi := 1015604, k := 53006403598085, N0 := 724513093177543057244844171352766449915, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (71, 1), (2334184094399, 1), (115547098907819381081, 1)], hprime := hprime_2588, heq := rfl },
  { C := 125067215, D := 65691648, P := 215204669293, Q := 204859388160, lo := 507933, hi := 1015863, k := 52989532646365, N0 := 724421269696287364859835301128771916835, pe := [(5, 1), (7, 1), (23, 1), (899902198380481198583646336805927847, 1)], hprime := hprime_2589, heq := rfl },
  { C := 125067215, D := 65691648, P := 215197850009, Q := 204852896640, lo := 507998, hi := 1015992, k := 52981097170505, N0 := 724375360137836969460700097788969875895, pe := [(5, 1), (7, 1), (23, 1), (27217564064161, 1), (33061194078641649553099, 1)], hprime := hprime_2590, heq := rfl },
  { C := 125067215, D := 65691648, P := 215194440367, Q := 204849650880, lo := 508030, hi := 1016057, k := 52976879432575, N0 := 724352405904156134459474804062117661825, pe := [(5, 2), (7, 1), (23, 1), (599, 1), (1464058511, 1), (2088417647, 1), (98261052557471, 1)], hprime := hprime_2591, heq := rfl },
  { C := 125067215, D := 65691648, P := 9817940729, Q := 9345974400, lo := 508031, hi := 1016058, k := 2416992522665, N0 := 1507747527187899557258823325687541335, pe := [(5, 1), (7, 1), (17, 1), (1061, 1), (664061, 1), (53277312983, 1), (67506561419051, 1)], hprime := hprime_2592, heq := rfl },
  { C := 125067215, D := 65691648, P := 215187621083, Q := 204843159360, lo := 508095, hi := 1016187, k := 52968443956715, N0 := 724306498527883189853708832494510846485, pe := [(5, 1), (7, 1), (23, 1), (1129, 1), (17971, 1), (44346598636277254494145502803, 1)], hprime := hprime_2593, heq := rfl },
  { C := 125067215, D := 65691648, P := 93014076451, Q := 88542720000, lo := 508151, hi := 1016299, k := 22892881466035, N0 := 135327222814670832031181616151419333965, pe := [(5, 1), (7, 1), (3866492080419166629462331890040552399, 1)], hprime := hprime_2594, heq := rfl },
  { C := 125067215, D := 65691648, P := 13375279129, Q := 12732305040, lo := 508250, hi := 1016497, k := 3291320956105, N0 := 2798295156838215371169124466643946295, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (23, 2), (967, 1), (707214337544423042698732679, 1)], hprime := hprime_2595, heq := rfl },
  { C := 125067215, D := 65691648, P := 140460891523, Q := 133708680000, lo := 508263, hi := 1016523, k := 34563010561555, N0 := 308601941382507796537332500723159038445, pe := [(5, 1), (7, 1), (113, 1), (131, 1), (4418587, 1), (41105837, 1), (3279396766403990411, 1)], hprime := hprime_2596, heq := rfl },
  { C := 125067215, D := 65691648, P := 215167163231, Q := 204823684800, lo := 508289, hi := 1016576, k := 52943137529135, N0 := 724168785127774159209887844880471302865, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (6011, 1), (138071, 1), (382786003, 1), (42263345349805753, 1)], hprime := hprime_2597, heq := rfl },
  { C := 125067215, D := 65691648, P := 11004124357, Q := 10475136000, lo := 508429, hi := 1016855, k := 2706884600245, N0 := 1894082064678037087143634873628679755, pe := [(5, 1), (7, 1), (54116630419372488204103853532247993, 1)], hprime := hprime_2598, heq := rfl },
  { C := 125067215, D := 65691648, P := 215146705379, Q := 204804210240, lo := 508484, hi := 1016965, k := 52917831101555, N0 := 724031084820729833326282247899603112845, pe := [(5, 1), (7, 1), (19, 2), (23, 1), (29, 1), (41, 1), (20717943001447, 1), (101140626936488683, 1)], hprime := hprime_2599, heq := rfl },
  { C := 125067215, D := 65691648, P := 34871129801, Q := 33194810880, lo := 508577, hi := 1017151, k := 8575396486265, N0 := 19020408893121788310636617562917036935, pe := [(5, 1), (7, 1), (47, 1), (59, 1), (163, 1), (75821, 1), (15857138616805703668786879, 1)], hprime := hprime_2600, heq := rfl },
  { C := 125067215, D := 65691648, P := 140440349047, Q := 133689124800, lo := 508724, hi := 1017445, k := 34526643146695, N0 := 308511681055125441336390768090102837305, pe := [(5, 1), (7, 1), (29, 1), (4441, 1), (1237091, 1), (55325219980520030741141677, 1)], hprime := hprime_2601, heq := rfl },
  { C := 125067215, D := 65691648, P := 140436925301, Q := 133685865600, lo := 508801, hi := 1017599, k := 34520581910885, N0 := 308496638950723500997515203831511273115, pe := [(5, 1), (7, 1), (21859, 1), (403229319013055754736545527283971, 1)], hprime := hprime_2602, heq := rfl },
  { C := 125067215, D := 65691648, P := 93000296843, Q := 88529602560, lo := 508861, hi := 1017718, k := 22857575535515, N0 := 135287129201113813547536132533143235685, pe := [(5, 1), (7, 1), (17, 1), (1327, 1), (1667, 1), (83521275557, 1), (1230653735689136071, 1)], hprime := hprime_2603, heq := rfl },
  { C := 125067215, D := 65691648, P := 215102380033, Q := 204762015360, lo := 508907, hi := 1017810, k := 52863000508465, N0 := 723732779071952989408653475085407094735, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (233, 1), (6225119, 1), (132092779543, 1), (59398108262333, 1)], hprime := hprime_2604, heq := rfl },
  { C := 125067215, D := 65691648, P := 13374313091, Q := 12731385408, lo := 508925, hi := 1017846, k := 3286719933203, N0 := 2797890946859831953952617742031508717, pe := [(7, 1), (17, 1), (23, 1), (31, 1), (716297655343331, 1), (46036337172676481, 1)], hprime := hprime_2605, heq := rfl },
  { C := 125067215, D := 65691648, P := 140426654063, Q := 133676088000, lo := 509032, hi := 1018061, k := 34502398203455, N0 := 308451514837795026600228038793309956545, pe := [(5, 1), (7, 1), (13, 1), (3413, 1), (2683463, 1), (74019067749519585590022221, 1)], hprime := hprime_2606, heq := rfl },
  { C := 125067215, D := 65691648, P := 52950359831, Q := 50404939200, lo := 509043, hi := 1018082, k := 13009464562535, N0 := 43855659148770009134733275115639565465, pe := [(5, 1), (7, 1), (29, 1), (13759, 1), (46567, 1), (459671, 1), (24140239, 1), (6077231757983, 1)], hprime := hprime_2607, heq := rfl },
  { C := 125067215, D := 65691648, P := 18774640091, Q := 17872108800, lo := 509150, hi := 1018296, k := 4611805888235, N0 := 5513546629004592046870703270882623765, pe := [(5, 1), (7, 2), (13, 1), (4003, 1), (432450123083087374176644068823, 1)], hprime := hprime_2608, heq := rfl },
  { C := 125067215, D := 65691648, P := 215064873971, Q := 204726312000, lo := 509265, hi := 1018527, k := 52816605391235, N0 := 723480414523199577394013766307843888765, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (3301, 1), (11587, 1), (232644609044159504860997579, 1)], hprime := hprime_2609, heq := rfl },
  { C := 125067215, D := 65691648, P := 69946783469, Q := 66584313600, lo := 509320, hi := 1018637, k := 17175989756765, N0 := 76528518678049021496427023992828419235, pe := [(5, 1), (7, 1), (449567, 1), (1819423, 1), (2673173562749923725862081, 1)], hprime := hprime_2610, heq := rfl },
  { C := 125067215, D := 65691648, P := 92989962137, Q := 88519764480, lo := 509394, hi := 1018786, k := 22831096087625, N0 := 135257062889188920506930104765482318775, pe := [(5, 2), (7, 1), (47, 1), (16444627706892269970447429150818519, 1)], hprime := hprime_2611, heq := rfl },
  { C := 125067215, D := 65691648, P := 215051235403, Q := 204713328960, lo := 509395, hi := 1018788, k := 52799734439515, N0 := 723388656507267408810081849249706123685, pe := [(5, 1), (7, 1), (23, 1), (18620568887, 1), (46493221129, 1), (1037990151259279, 1)], hprime := hprime_2612, heq := rfl },
  { C := 125067215, D := 65691648, P := 140409535333, Q := 133659792000, lo := 509417, hi := 1018832, k := 34472092024405, N0 := 308376315317172058002547856188219015595, pe := [(5, 1), (7, 1), (739, 1), (380333, 1), (603375319, 1), (51953759740838976089, 1)], hprime := hprime_2613, heq := rfl },
  { C := 125067215, D := 65691648, P := 215030777551, Q := 204693854400, lo := 509591, hi := 1019179, k := 52774428011935, N0 := 723251030394256409901030132523475604065, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (359, 1), (1051, 1), (1561367, 1), (28774987941215698905787, 1)], hprime := hprime_2614, heq := rfl },
  { C := 125067215, D := 65691648, P := 2171683859, Q := 2067287040, lo := 509594, hi := 1019185, k := 532987701155, N0 := 73770209588280707562239030306609245, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (103, 1), (92594134075072589681549670589, 1)], hprime := hprime_2615, heq := rfl },
  { C := 125067215, D := 65691648, P := 215023958267, Q := 204687362880, lo := 509656, hi := 1019310, k := 52765992536075, N0 := 723205157932822677989171869310992398325, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (913059023, 1), (157786719011, 1), (95936303257877, 1)], hprime := hprime_2616, heq := rfl },
  { C := 125067215, D := 65691648, P := 140395840349, Q := 133646755200, lo := 509726, hi := 1019449, k := 34447847081165, N0 := 308316162301505722982422293316866390835, pe := [(5, 1), (7, 1), (3389, 1), (6969661, 1), (58244281, 1), (6403121388261832369, 1)], hprime := hprime_2617, heq := rfl },
  { C := 125067215, D := 65691648, P := 8103893821, Q := 7714324800, lo := 509880, hi := 1019757, k := 1987790362285, N0 := 1027247976005166180061052869720549715, pe := [(5, 1), (7, 1), (13, 1), (13613, 1), (165847929137736985422152688521, 1)], hprime := hprime_2618, heq := rfl },
  { C := 125067215, D := 65691648, P := 140388992857, Q := 133640236800, lo := 509881, hi := 1019758, k := 34435724609545, N0 := 308286087993949902091699039618763454455, pe := [(5, 1), (7, 1), (17, 1), (919, 1), (91249, 1), (1917736607, 1), (3221843030102776117, 1)], hprime := hprime_2619, heq := rfl },
  { C := 125067215, D := 65691648, P := 140385569111, Q := 133636977600, lo := 509958, hi := 1019913, k := 34429663373735, N0 := 308271051390241328301172294704105330265, pe := [(5, 1), (7, 1), (1451, 1), (26701, 1), (3866704298341, 1), (58793430173871769, 1)], hprime := hprime_2620, heq := rfl },
  { C := 125067215, D := 65691648, P := 69939851353, Q := 66577714560, lo := 509958, hi := 1019913, k := 17152806297865, N0 := 76513350436537346025460998094988697335, pe := [(5, 1), (7, 2), (19, 1), (269, 1), (61103382809017242542464231285853, 1)], hprime := hprime_2621, heq := rfl },
  { C := 125067215, D := 65691648, P := 214989861847, Q := 204654905280, lo := 509983, hi := 1019963, k := 52723815156775, N0 := 722975817447428526363572870970528625625, pe := [(5, 4), (7, 1), (17, 1), (23, 1), (1019, 1), (1051, 1), (19993, 1), (4684660993, 1), (4213431344233, 1)], hprime := hprime_2622, heq := rfl },
  { C := 125067215, D := 65691648, P := 140378721619, Q := 133630459200, lo := 510113, hi := 1020223, k := 34417540902115, N0 := 308240979282962854029788568743575769885, pe := [(5, 1), (7, 1), (1642483, 1), (5361933805324236085240431168517, 1)], hprime := hprime_2623, heq := rfl },
  { C := 125067215, D := 65691648, P := 214972813637, Q := 204638676480, lo := 510147, hi := 1020291, k := 52702726467125, N0 := 722861160843340518009331070376516899275, pe := [(5, 2), (7, 1), (23, 1), (37, 1), (47, 1), (103273625642400396888242485383049, 1)], hprime := hprime_2624, heq := rfl },
  { C := 125067215, D := 65691648, P := 44978066779, Q := 42815888640, lo := 510344, hi := 1020685, k := 11022558606955, N0 := 31643854500767339386625740509249751445, pe := [(5, 1), (7, 1), (79, 1), (113, 1), (830497, 1), (121948856357702174109865433, 1)], hprime := hprime_2625, heq := rfl },
  { C := 125067215, D := 65691648, P := 6861228307, Q := 6531396480, lo := 510423, hi := 1020842, k := 1681189543075, N0 := 736362308187193960284419405478847325, pe := [(5, 2), (7, 4), (23, 1), (29, 1), (101, 1), (50263, 1), (70143889, 1), (51650428247797, 1)], hprime := hprime_2626, heq := rfl },
  { C := 125067215, D := 65691648, P := 22994045621, Q := 21888679680, lo := 510434, hi := 1020866, k := 5634045209765, N0 := 8270249016949779644522159557738009435, pe := [(5, 1), (7, 2), (33756118436529712834784324725461263, 1)], hprime := hprime_2627, heq := rfl },
  { C := 125067215, D := 65691648, P := 214942126859, Q := 204609464640, lo := 510442, hi := 1020880, k := 52664766825755, N0 := 722654801868845336302072762915345660645, pe := [(5, 1), (7, 1), (23, 1), (7879, 1), (166022329471, 1), (686273783737985845321, 1)], hprime := hprime_2628, heq := rfl },
  { C := 125067215, D := 65691648, P := 11000735953, Q := 10471910400, lo := 510481, hi := 1020958, k := 2695176597505, N0 := 1892915772977083996902066484862570495, pe := [(5, 1), (7, 1), (54083307799345257054344756710359157, 1)], hprime := hprime_2629, heq := rfl },
  { C := 125067215, D := 65691648, P := 214921669007, Q := 204589990080, lo := 510638, hi := 1021274, k := 52639460398175, N0 := 722517245585512762780836462899362360225, pe := [(5, 2), (7, 1), (23, 2), (227, 1), (352815553, 1), (97449792346529366828213, 1)], hprime := hprime_2630, heq := rfl },
  { C := 125067215, D := 65691648, P := 69929453179, Q := 66567816000, lo := 510918, hi := 1021833, k := 17118031109515, N0 := 76490600893051783029402143353049850485, pe := [(5, 1), (7, 1), (6771707, 1), (322731881311681015602975073253, 1)], hprime := hprime_2631, heq := rfl },
  { C := 125067215, D := 65691648, P := 9114024193, Q := 8675896320, lo := 510920, hi := 1021836, k := 2231014738225, N0 := 1299296182149495128877610868396308175, pe := [(5, 2), (7, 2), (13, 1), (42979, 1), (455597, 1), (4166693538594540906517, 1)], hprime := hprime_2632, heq := rfl },
  { C := 125067215, D := 65691648, P := 214887572587, Q := 204557532480, lo := 510967, hi := 1021931, k := 52597283018875, N0 := 722288014208991150823699053168659867525, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (8531182411, 1), (1107086855747178415747549, 1)], hprime := hprime_2633, heq := rfl },
  { C := 125067215, D := 65691648, P := 214877343661, Q := 204547795200, lo := 511065, hi := 1022128, k := 52584629805085, N0 := 722219251888111382315007833509083602915, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (6848601317036758639372318368110413, 1)], hprime := hprime_2634, heq := rfl },
  { C := 125067215, D := 65691648, P := 214870524377, Q := 204541303680, lo := 511131, hi := 1022260, k := 52576194329225, N0 := 722173412159339412303688046879528781175, pe := [(5, 2), (7, 1), (23, 1), (641, 1), (139858139, 1), (2001381292186079281645373, 1)], hprime := hprime_2635, heq := rfl },
  { C := 125067215, D := 65691648, P := 214860295451, Q := 204531566400, lo := 511230, hi := 1022457, k := 52563541115435, N0 := 722104655293903270778419906650440580565, pe := [(5, 1), (7, 1), (23, 1), (727, 1), (1837919025049, 1), (671341477844485008271, 1)], hprime := hprime_2636, heq := rfl },
  { C := 125067215, D := 65691648, P := 140327365429, Q := 133581571200, lo := 511277, hi := 1022551, k := 34326622364965, N0 := 308015485234267912655375588463038307035, pe := [(5, 1), (7, 1), (23, 1), (31, 1), (173, 1), (197383, 1), (361459070993015653557979603, 1)], hprime := hprime_2637, heq := rfl },
  { C := 125067215, D := 65691648, P := 140323941683, Q := 133578312000, lo := 511355, hi := 1022706, k := 34320561129155, N0 := 308000455231391378722867426761100310845, pe := [(5, 1), (7, 1), (4811900064168889, 1), (1828802113356258948503, 1)], hprime := hprime_2638, heq := rfl },
  { C := 125067215, D := 65691648, P := 214846656883, Q := 204518583360, lo := 511362, hi := 1022720, k := 52546670163715, N0 := 722012984565069133929257260480111839485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (37, 1), (13513, 1), (58449530724439, 1), (2360865499915031, 1)], hprime := hprime_2639, heq := rfl },
  { C := 125067215, D := 65691648, P := 214839837599, Q := 204512091840, lo := 511428, hi := 1022852, k := 52538234687855, N0 := 721967151382829516298045169167142694545, pe := [(5, 1), (7, 1), (23, 1), (89, 1), (97, 1), (6459157, 1), (16083626381223707896607249, 1)], hprime := hprime_2640, heq := rfl },
  { C := 125067215, D := 65691648, P := 140317094191, Q := 133571793600, lo := 511510, hi := 1023018, k := 34308438657535, N0 := 307970396325776984167520867226011006465, pe := [(5, 1), (7, 1), (19, 1), (19278201866168171, 1), (24022643872519521851, 1)], hprime := hprime_2641, heq := rfl },
  { C := 125067215, D := 65691648, P := 10999041751, Q := 10470297600, lo := 511513, hi := 1023023, k := 2689322596135, N0 := 1892332761821333530363224495763867865, pe := [(5, 1), (7, 2), (101, 1), (668567, 1), (8404819, 1), (13609330114215587149, 1)], hprime := hprime_2642, heq := rfl },
  { C := 125067215, D := 65691648, P := 214829608673, Q := 204502354560, lo := 511526, hi := 1023050, k := 52525581474065, N0 := 721898404337191903342938571912933009135, pe := [(5, 1), (7, 1), (23, 1), (173, 1), (2111, 1), (1558807, 1), (1575264615285605311415767, 1)], hprime := hprime_2643, heq := rfl },
  { C := 125067215, D := 65691648, P := 214826199031, Q := 204499108800, lo := 511559, hi := 1023116, k := 52521363736135, N0 := 721875489382705182622359450085594855865, pe := [(5, 1), (7, 1), (23, 1), (617, 1), (2803, 1), (2031713, 1), (255208887506566835705711, 1)], hprime := hprime_2644, heq := rfl },
  { C := 125067215, D := 65691648, P := 214809150821, Q := 204482880000, lo := 511724, hi := 1023445, k := 52500275046485, N0 := 721760920065715206002886920379392153515, pe := [(5, 1), (7, 1), (23, 1), (199, 1), (1517273, 1), (2969481862806257535883414049, 1)], hprime := hprime_2645, heq := rfl },
  { C := 125067215, D := 65691648, P := 92941733509, Q := 88473853440, lo := 511901, hi := 1023798, k := 22707525330805, N0 := 135116797613625288968220271238254483595, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (571, 1), (65529517, 1), (263870880731747636982241, 1)], hprime := hprime_2646, heq := rfl },
  { C := 125067215, D := 65691648, P := 140293127969, Q := 133548979200, lo := 512056, hi := 1024109, k := 34266010006865, N0 := 307865201707582672975340429475458665135, pe := [(5, 1), (7, 1), (13, 1), (9062519, 1), (74662112922438246850278780463, 1)], hprime := hprime_2647, heq := rfl },
  { C := 125067215, D := 65691648, P := 15316296979, Q := 14580014400, lo := 512141, hi := 1024279, k := 3740323018915, N0 := 3669402591750459727245129829659445085, pe := [(5, 1), (7, 2), (37354882043, 1), (400942329799774015365131, 1)], hprime := hprime_2648, heq := rfl },
  { C := 125067215, D := 65691648, P := 69915588947, Q := 66554617920, lo := 512204, hi := 1024405, k := 17071664191715, N0 := 76460273430130672760718680692796761885, pe := [(5, 1), (7, 2), (23, 1), (2381, 1), (7543177, 1), (755489151546532956509123, 1)], hprime := hprime_2649, heq := rfl },
  { C := 125067215, D := 65691648, P := 214744367623, Q := 204421210560, lo := 512352, hi := 1024701, k := 52420138025815, N0 := 721325639583896424996922114839240457385, pe := [(5, 1), (7, 1), (23, 1), (4282799, 1), (329701245001, 1), (634581211411431043, 1)], hprime := hprime_2650, heq := rfl },
  { C := 125067215, D := 65691648, P := 214737548339, Q := 204414719040, lo := 512418, hi := 1024833, k := 52411702549955, N0 := 721279828223431315299402341248223568445, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (59, 1), (323115682153969764028644601446613, 1)], hprime := hprime_2651, heq := rfl },
  { C := 125067215, D := 65691648, P := 175836942761, Q := 167383843200, lo := 5124382, hi := 10248762, k := 4291530506585, N0 := 483623383616834277638646599415525621415, pe := [(5, 1), (7, 1), (23, 1), (10091, 1), (2508307, 1), (169613904617, 1), (139937806625107, 1)], hprime := hprime_2652, heq := rfl },
  { C := 125067215, D := 65691648, P := 140276009239, Q := 133532683200, lo := 512447, hi := 1024891, k := 34235703827815, N0 := 307790073695973469506194898341502444185, pe := [(5, 1), (7, 1), (2185523, 1), (4023751800186610704115803315617, 1)], hprime := hprime_2653, heq := rfl },
  { C := 125067215, D := 65691648, P := 92927953901, Q := 88460736000, lo := 512622, hi := 1025241, k := 22672219400285, N0 := 135076735186011237061599467188347639715, pe := [(5, 1), (7, 1), (13, 1), (4998319, 1), (59394357475735534401654613067, 1)], hprime := hprime_2654, heq := rfl },
  { C := 125067215, D := 65691648, P := 34860456599, Q := 33184650240, lo := 512649, hi := 1025295, k := 8504673089255, N0 := 19008767011939463937985988018266917145, pe := [(5, 1), (7, 1), (23, 1), (1033, 1), (543930938132761, 1), (42025605950392453, 1)], hprime := hprime_2655, heq := rfl },
  { C := 125067215, D := 65691648, P := 140265738001, Q := 133522905600, lo := 512682, hi := 1025360, k := 34217520120385, N0 := 307745001289562640663386635136275463615, pe := [(5, 1), (7, 1), (37557367591, 1), (7649187630157, 1), (30606417927247, 1)], hprime := hprime_2656, heq := rfl },
  { C := 125067215, D := 65691648, P := 214706861561, Q := 204385507200, lo := 512716, hi := 1025429, k := 52373742908585, N0 := 721073695104302290705859522209258179415, pe := [(5, 1), (7, 1), (23, 1), (1021, 1), (37495682383, 1), (23397893966888879612521, 1)], hprime := hprime_2657, heq := rfl },
  { C := 125067215, D := 65691648, P := 44967520513, Q := 42805848960, lo := 512743, hi := 1025482, k := 10968426690865, N0 := 31629016517494191757214075731987056335, pe := [(5, 1), (7, 1), (31, 1), (53, 1), (1373, 1), (400598706828864898821161765179, 1)], hprime := hprime_2658, heq := rfl },
  { C := 125067215, D := 65691648, P := 214693222993, Q := 204372524160, lo := 512849, hi := 1025695, k := 52356871956865, N0 := 720982089840791677657773829204786206335, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (653, 1), (46575961, 1), (1549886835168834399138061, 1)], hprime := hprime_2659, heq := rfl },
  { C := 125067215, D := 65691648, P := 214686403709, Q := 204366032640, lo := 512915, hi := 1025827, k := 52348436481005, N0 := 720936289391213821927100214474745445395, pe := [(5, 1), (7, 1), (23, 2), (331, 1), (683, 1), (104900449, 1), (1641901599715502272009, 1)], hprime := hprime_2660, heq := rfl },
  { C := 125067215, D := 65691648, P := 140255466763, Q := 133513128000, lo := 512917, hi := 1025830, k := 34199336412955, N0 := 307699932183567831749587663537408547045, pe := [(5, 1), (7, 1), (31, 1), (193, 1), (59197, 1), (581173, 1), (42710556053886200894569, 1)], hprime := hprime_2661, heq := rfl },
  { C := 125067215, D := 65691648, P := 122626598609, Q := 116731507200, lo := 5129231, hi := 10258459, k := 2990033227265, N0 := 235210338507268451781311791256549044735, pe := [(5, 1), (7, 1), (37, 1), (89, 1), (505907, 1), (3855886304783, 1), (1046168702843437, 1)], hprime := hprime_2662, heq := rfl },
  { C := 125067215, D := 65691648, P := 214682994067, Q := 204362786880, lo := 512948, hi := 1025894, k := 52344218743075, N0 := 720913389711969256760105715052773871325, pe := [(5, 2), (7, 1), (23, 1), (89, 1), (571, 1), (1511, 1), (2297, 1), (544469803237, 1), (1865055819173, 1)], hprime := hprime_2663, heq := rfl },
  { C := 125067215, D := 65691648, P := 140252043017, Q := 133509868800, lo := 512995, hi := 1025987, k := 34193275177145, N0 := 307684909881662010984767848916977366855, pe := [(5, 1), (7, 1), (19, 1), (59, 1), (1936911833395897, 1), (4048766098208146069, 1)], hprime := hprime_2664, heq := rfl },
  { C := 125067215, D := 65691648, P := 52925899969, Q := 50381654400, lo := 513025, hi := 1026047, k := 12902513486065, N0 := 43815150517599418247070505571927217935, pe := [(5, 1), (7, 1), (1493, 1), (22458217, 1), (34174211, 1), (1092503118952188451, 1)], hprime := hprime_2665, heq := rfl },
  { C := 125067215, D := 65691648, P := 214672765141, Q := 204353049600, lo := 513048, hi := 1026093, k := 52331565529285, N0 := 720844692856413012052491448559054374715, pe := [(5, 1), (7, 1), (23, 1), (92051, 1), (132347, 1), (166399, 1), (441725530350467345921, 1)], hprime := hprime_2666, heq := rfl },
  { C := 125067215, D := 65691648, P := 6559271471, Q := 6243955200, lo := 513058, hi := 1026114, k := 1598945415935, N0 := 672975131168679760546941882206072065, pe := [(5, 1), (7, 1), (67, 1), (286982998366174737973109544650777, 1)], hprime := hprime_2667, heq := rfl },
  { C := 125067215, D := 65691648, P := 6827131687, Q := 6498938880, lo := 513125, hi := 1026247, k := 1664025606775, N0 := 729061835100533295459179420934751625, pe := [(5, 3), (7, 1), (23, 1), (457, 1), (189032982885731, 1), (419348107939399, 1)], hprime := hprime_2668, heq := rfl },
  { C := 125067215, D := 65691648, P := 32501939881, Q := 30939511680, lo := 513371, hi := 1026739, k := 7918134795865, N0 := 16523664539459352087716226299202855335, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (77088223, 1), (322639422013, 1), (11623761080143, 1)], hprime := hprime_2669, heq := rfl },
  { C := 125067215, D := 65691648, P := 140234924287, Q := 133493572800, lo := 513388, hi := 1026772, k := 34162968998095, N0 := 307609803872826273709017595158754905905, pe := [(5, 1), (7, 1), (37, 1), (41, 1), (5793573855783525260552172429772199, 1)], hprime := hprime_2670, heq := rfl },
  { C := 125067215, D := 65691648, P := 214635259079, Q := 204317346240, lo := 513414, hi := 1026824, k := 52285170412055, N0 := 720592832390650733306144279158588282345, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (10588768357, 1), (19123760473, 1), (74924405010971, 1)], hprime := hprime_2671, heq := rfl },
  { C := 125067215, D := 65691648, P := 214631849437, Q := 204314100480, lo := 513447, hi := 1026891, k := 52280952674125, N0 := 720569938166849795122572859167104772275, pe := [(5, 2), (7, 1), (23, 1), (557, 1), (339389919431239, 1), (947013392975290097, 1)], hprime := hprime_2672, heq := rfl },
  { C := 125067215, D := 65691648, P := 214614801227, Q := 204297871680, lo := 513613, hi := 1027223, k := 52259863984475, N0 := 720455472503288731188138838640175285925, pe := [(5, 2), (7, 1), (23, 1), (1274018620382947, 1), (140496493209980976911, 1)], hprime := hprime_2673, heq := rfl },
  { C := 125067215, D := 65691648, P := 92907284489, Q := 88441059840, lo := 513708, hi := 1027412, k := 22619260504505, N0 := 135016652682426932979177075245047821895, pe := [(5, 1), (7, 1), (1609, 1), (868198703887, 1), (2761494071526940702859, 1)], hprime := hprime_2674, heq := rfl },
  { C := 125067215, D := 65691648, P := 24584095321, Q := 23402292480, lo := 513740, hi := 1027476, k := 5984886413065, N0 := 9453579175003540531866219688563878135, pe := [(5, 1), (7, 1), (17, 1), (43, 1), (6360659, 1), (87806491, 1), (661579606391119399, 1)], hprime := hprime_2675, heq := rfl },
  { C := 125067215, D := 65691648, P := 22495807717, Q := 21414355200, lo := 5138323, hi := 10276643, k := 547550041045, N0 := 7915716381126101772338350539476134955, pe := [(5, 1), (7, 1), (226163325175031479209667158270746713, 1)], hprime := hprime_2676, heq := rfl },
  { C := 125067215, D := 65691648, P := 214573885523, Q := 204258922560, lo := 514013, hi := 1028023, k := 52209251129315, N0 := 720180792007758841232774129502863353885, pe := [(5, 1), (7, 1), (23, 1), (3671, 1), (42667, 1), (726521, 1), (122104757, 1), (64385549369633, 1)], hprime := hprime_2677, heq := rfl },
  { C := 125067215, D := 65691648, P := 140204110573, Q := 133464240000, lo := 514096, hi := 1028188, k := 34108417875805, N0 := 307474636159834086115732179638474924195, pe := [(5, 1), (7, 1), (13, 3), (1823, 1), (23933510063, 1), (91646973978925576909, 1)], hprime := hprime_2678, heq := rfl },
  { C := 125067215, D := 65691648, P := 140200686827, Q := 133460980800, lo := 514174, hi := 1028346, k := 34102356639995, N0 := 307459619358621631899261184361977184005, pe := [(5, 1), (7, 1), (8784560553103475197121748124627919543, 1)], hprime := hprime_2679, heq := rfl },
  { C := 125067215, D := 65691648, P := 44960489669, Q := 42799155840, lo := 514355, hi := 1028706, k := 10932338746805, N0 := 31619126461769432214135246164862507595, pe := [(5, 1), (7, 1), (903403613193412348975292747567500217, 1)], hprime := hprime_2680, heq := rfl },
  { C := 125067215, D := 65691648, P := 13366584787, Q := 12724028352, lo := 514391, hi := 1028780, k := 3249911749987, N0 := 2794658318085273459140789607729865373, pe := [(7, 1), (17, 1), (23, 1), (1021066247016906634687902669978029, 1)], hprime := hprime_2681, heq := rfl },
  { C := 125067215, D := 65691648, P := 8100452531, Q := 7711048800, lo := 514614, hi := 1029224, k := 1968668973635, N0 := 1026375708248648647143565312491218365, pe := [(5, 1), (7, 1), (13, 1), (71, 1), (6949, 1), (406579, 1), (28347242491, 1), (396696661513, 1)], hprime := hprime_2682, heq := rfl },
  { C := 125067215, D := 65691648, P := 214502283041, Q := 204190761600, lo := 514715, hi := 1029426, k := 52120678632785, N0 := 719700227161329317127959023356841751215, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (823, 1), (103841, 1), (132421947637672851911013179, 1)], hprime := hprime_2683, heq := rfl },
  { C := 125067215, D := 65691648, P := 92886615077, Q := 88421383680, lo := 514799, hi := 1029595, k := 22566301608725, N0 := 134956583544246757429765260259620541675, pe := [(5, 2), (7, 3), (1033, 1), (1451, 1), (1640467, 1), (6400659352243724397629, 1)], hprime := hprime_2684, heq := rfl },
  { C := 125067215, D := 65691648, P := 17661027037, Q := 16812028800, lo := 514801, hi := 1029599, k := 4290633632845, N0 := 4878875238103001671062291544416351155, pe := [(5, 1), (7, 1), (139396435374371476316065472697610033, 1)], hprime := hprime_2685, heq := rfl },
  { C := 125067215, D := 65691648, P := 140173296859, Q := 133434907200, lo := 514806, hi := 1029609, k := 34053866753515, N0 := 307339498150586077883530388575435518485, pe := [(5, 1), (7, 1), (5381, 1), (6030769, 1), (40528301431, 1), (6676613635860269, 1)], hprime := hprime_2686, heq := rfl },
  { C := 125067215, D := 65691648, P := 214488644473, Q := 204177778560, lo := 514849, hi := 1029694, k := 52103807681065, N0 := 719608709184916735814642601240178802135, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (110056188481429, 1), (153253426285554428611, 1)], hprime := hprime_2687, heq := rfl },
  { C := 125067215, D := 65691648, P := 10993394411, Q := 10464921600, lo := 514987, hi := 1029971, k := 2669809258235, N0 := 1890390039832327909146806261248405765, pe := [(5, 1), (7, 1), (125269, 1), (431161292859441432698958985691, 1)], hprime := hprime_2688, heq := rfl },
  { C := 125067215, D := 65691648, P := 214471596263, Q := 204161549760, lo := 515016, hi := 1030029, k := 52082718991415, N0 := 719494319897566449648131692740082211785, pe := [(5, 1), (7, 1), (23, 1), (1549, 1), (577005657745583365463698633652713, 1)], hprime := hprime_2689, heq := rfl },
  { C := 125067215, D := 65691648, P := 92879725273, Q := 88414824960, lo := 515164, hi := 1030324, k := 22548648643465, N0 := 134936563468276505253963672366227567735, pe := [(5, 1), (7, 1), (19, 1), (43, 1), (1217, 1), (3329, 1), (1727692117, 1), (674169063362425273, 1)], hprime := hprime_2690, heq := rfl },
  { C := 125067215, D := 65691648, P := 44956974247, Q := 42795809280, lo := 515165, hi := 1030326, k := 10914294774775, N0 := 31614182013844254105554515466615407625, pe := [(5, 3), (7, 1), (23, 1), (291317053249, 1), (5392375812620596197149, 1)], hprime := hprime_2691, heq := rfl },
  { C := 125067215, D := 65691648, P := 7334078237, Q := 6981515520, lo := 515197, hi := 1030390, k := 1780399053965, N0 := 841354221551508486484875089731019635, pe := [(5, 1), (7, 1), (24038692044328813899567859706600561, 1)], hprime := hprime_2692, heq := rfl },
  { C := 125067215, D := 65691648, P := 214451138411, Q := 204142075200, lo := 515217, hi := 1030432, k := 52057412563835, N0 := 719357064754722085611849377287040044165, pe := [(5, 1), (7, 1), (23, 2), (97, 1), (769, 1), (56951, 1), (9145793017502395285165777, 1)], hprime := hprime_2693, heq := rfl },
  { C := 125067215, D := 65691648, P := 214447728769, Q := 204138829440, lo := 515251, hi := 1030499, k := 52053194825905, N0 := 719334190170518204568601043245313564495, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (599, 1), (3469, 1), (806819695424648270279305733, 1)], hprime := hprime_2694, heq := rfl },
  { C := 125067215, D := 65691648, P := 11621168863, Q := 11062517760, lo := 515287, hi := 1030570, k := 2820627210415, N0 := 2112454797192164775922316579428392785, pe := [(5, 1), (7, 1), (47, 1), (7377273247241, 1), (174070690745405539213, 1)], hprime := hprime_2695, heq := rfl },
  { C := 125067215, D := 65691648, P := 140149330637, Q := 133412092800, lo := 515360, hi := 1030717, k := 34011438102845, N0 := 307234411345981751038986809965978601155, pe := [(5, 1), (7, 1), (31, 1), (317, 1), (23944064143582879, 1), (37306369635035701, 1)], hprime := hprime_2696, heq := rfl },
  { C := 125067215, D := 65691648, P := 18476446271, Q := 17588249280, lo := 515452, hi := 1030901, k := 4483064921615, N0 := 5339796269081846933988328549584601585, pe := [(5, 1), (7, 1), (269, 1), (49451, 1), (168723019, 1), (67975896993859479071, 1)], hprime := hprime_2697, heq := rfl },
  { C := 125067215, D := 65691648, P := 214427270917, Q := 204119354880, lo := 515452, hi := 1030902, k := 52027888398325, N0 := 719196950302915996085903350197637976075, pe := [(5, 2), (7, 1), (23, 1), (10247, 1), (17257, 1), (1010461840129199758386665597, 1)], hprime := hprime_2698, heq := rfl },
  { C := 125067215, D := 65691648, P := 6518609639, Q := 6205248000, lo := 515497, hi := 1030991, k := 1581515522615, N0 := 664657254987528753823617066466557385, pe := [(5, 1), (7, 1), (19, 1), (691, 2), (42282523, 1), (49506145712882393963, 1)], hprime := hprime_2699, heq := rfl },
  { C := 125067215, D := 65691648, P := 8099764273, Q := 7710393600, lo := 515571, hi := 1031140, k := 1964844695905, N0 := 1026201299156380875308066228853096095, pe := [(5, 1), (7, 3), (13, 1), (3229, 1), (14254665756589609224544334029, 1)], hprime := hprime_2700, heq := rfl },
  { C := 125067215, D := 65691648, P := 92869390567, Q := 88404986880, lo := 515712, hi := 1031421, k := 22522169195575, N0 := 134906536138780320434638494059028218825, pe := [(5, 2), (7, 1), (2953, 1), (37273, 1), (7003855002590298575364258791, 1)], hprime := hprime_2701, heq := rfl },
  { C := 125067215, D := 65691648, P := 6859280063, Q := 6529541760, lo := 515731, hi := 1031458, k := 1663414006415, N0 := 735944172945389013846727228752956785, pe := [(5, 1), (7, 1), (23, 1), (23537, 1), (38841669027799445347801926701, 1)], hprime := hprime_2702, heq := rfl },
  { C := 125067215, D := 65691648, P := 214386355213, Q := 204080405760, lo := 515856, hi := 1031709, k := 51977275543165, N0 := 718922509846905693401154136001800860035, pe := [(5, 1), (7, 1), (23, 1), (853, 1), (42465169, 1), (24654960636321536067186491, 1)], hprime := hprime_2703, heq := rfl },
  { C := 125067215, D := 65691648, P := 11242173227, Q := 10701741120, lo := 515930, hi := 1031857, k := 2725235878715, N0 := 1976916588989357192678602759458034885, pe := [(5, 1), (7, 1), (178302253, 1), (316784169373236321789671987, 1)], hprime := hprime_2704, heq := rfl },
  { C := 125067215, D := 65691648, P := 140121940669, Q := 133386019200, lo := 515995, hi := 1031987, k := 33962948216365, N0 := 307114334143493129410046568930904455635, pe := [(5, 1), (7, 1), (19, 2), (4759, 1), (5087, 1), (19013, 1), (167117, 1), (315992023025306657, 1)], hprime := hprime_2705, heq := rfl },
  { C := 125067215, D := 65691648, P := 214369307003, Q := 204064176960, lo := 516024, hi := 1032045, k := 51956186853515, N0 := 718808175113991677068874021806584909685, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (7765019, 1), (6052307758812429831958625297, 1)], hprime := hprime_2706, heq := rfl },
  { C := 125067215, D := 65691648, P := 15487320197, Q := 14742816000, lo := 516035, hi := 1032066, k := 3753549494645, N0 := 3751805835192614415151057613971785355, pe := [(5, 1), (23, 1), (648079, 1), (55316700053, 1), (910035430307957771, 1)], hprime := hprime_2707, heq := rfl },
  { C := 125067215, D := 65691648, P := 214359078077, Q := 204054439680, lo := 516125, hi := 1032248, k := 51943533639725, N0 := 718739578638598168856244416833845790675, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (101, 1), (685720866079, 1), (198332362389841861141, 1)], hprime := hprime_2708, heq := rfl },
  { C := 125067215, D := 65691648, P := 214348849151, Q := 204044702400, lo := 516226, hi := 1032450, k := 51930880425935, N0 := 718670985436470836833668659519399510065, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (1021, 1), (15520633, 1), (403780683797, 1), (2632556196241, 1)], hprime := hprime_2709, heq := rfl },
  { C := 125067215, D := 65691648, P := 140111669431, Q := 133376241600, lo := 516234, hi := 1032464, k := 33944764508935, N0 := 307069311243322599502377679821078435065, pe := [(5, 1), (7, 1), (1721, 1), (6997, 1), (8543, 1), (13613, 1), (6264860073282751116773, 1)], hprime := hprime_2710, heq := rfl },
  { C := 125067215, D := 65691648, P := 24015887473, Q := 22861359360, lo := 5162993, hi := 10325984, k := 581755752865, N0 := 9021615680537096748506511653621706335, pe := [(5, 1), (7, 2), (19, 1), (43, 1), (47, 1), (248546569, 1), (3858251654016109691093, 1)], hprime := hprime_2711, heq := rfl },
  { C := 125067215, D := 65691648, P := 214324981657, Q := 204021982080, lo := 516463, hi := 1032922, k := 51901356260425, N0 := 718510947360875525075645744456830337975, pe := [(5, 2), (7, 1), (23, 1), (293, 1), (8429, 1), (72280946452701544352010345007, 1)], hprime := hprime_2712, heq := rfl },
  { C := 125067215, D := 65691648, P := 140097974447, Q := 133363204800, lo := 516552, hi := 1033101, k := 33920519565695, N0 := 307009285843742368403944725728981618305, pe := [(5, 1), (7, 1), (17, 1), (131, 1), (8278556606184653, 1), (475782678935149933, 1)], hprime := hprime_2713, heq := rfl },
  { C := 125067215, D := 65691648, P := 214314752731, Q := 204012244800, lo := 516564, hi := 1033125, k := 51888703046635, N0 := 718442365069635447019916146003360185365, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (967, 1), (199312209227, 1), (356198695077754865929, 1)], hprime := hprime_2714, heq := rfl },
  { C := 125067215, D := 65691648, P := 315437809, Q := 300274128, lo := 516626, hi := 1033249, k := 76362833953, N0 := 1556378754527873810095172077199327, pe := [(7, 1), (17, 1), (73, 1), (97, 2), (853, 1), (182779, 1), (122131214447233687, 1)], hprime := hprime_2715, heq := rfl },
  { C := 125067215, D := 65691648, P := 214307933447, Q := 204005753280, lo := 516631, hi := 1033260, k := 51880267570775, N0 := 718396645360623270643904106844542771625, pe := [(5, 3), (7, 1), (23, 1), (41, 1), (53, 1), (233, 1), (701, 1), (4283, 1), (2524312093, 1), (9302584402883, 1)], hprime := hprime_2716, heq := rfl },
  { C := 125067215, D := 65691648, P := 10990570741, Q := 10462233600, lo := 516743, hi := 1033483, k := 2660052589285, N0 := 1889419052989841983488436603113874715, pe := [(5, 1), (7, 1), (13, 1), (211, 1), (931639, 1), (21124516520443731369093337, 1)], hprime := hprime_2717, heq := rfl },
  { C := 125067215, D := 65691648, P := 29557765141, Q := 28136868480, lo := 516864, hi := 1033724, k := 7152211957765, N0 := 13665671802847633055645581265410877435, pe := [(5, 1), (7, 1), (3251, 1), (348922945070087, 1), (344204420171865493, 1)], hprime := hprime_2718, heq := rfl },
  { C := 125067215, D := 65691648, P := 214284065953, Q := 203983032960, lo := 516868, hi := 1033733, k := 51850743405265, N0 := 718236637835512269993050436592706757935, pe := [(5, 1), (7, 1), (23, 1), (431, 1), (1471, 1), (6012400193, 1), (234063584564086638419, 1)], hprime := hprime_2719, heq := rfl },
  { C := 125067215, D := 65691648, P := 175806255983, Q := 167354631360, lo := 5169211, hi := 10338419, k := 4253570865215, N0 := 483454595191509405369451713839553537985, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (101, 1), (617, 1), (661, 1), (11981, 1), (82908227, 1), (863400304500299, 1)], hprime := hprime_2720, heq := rfl },
  { C := 125067215, D := 65691648, P := 84880662829, Q := 80800151040, lo := 5169468, hi := 10338932, k := 2053555976605, N0 := 112694978940843149758052543725805405795, pe := [(5, 1), (7, 2), (43, 1), (47, 1), (257, 1), (885602931632243636355333586603, 1)], hprime := hprime_2721, heq := rfl },
  { C := 125067215, D := 65691648, P := 214273837027, Q := 203973295680, lo := 516969, hi := 1033936, k := 51838090191475, N0 := 718168068637336896697536228772407958925, pe := [(5, 2), (7, 1), (23, 1), (971, 1), (167882557, 1), (1094549486649540726252971, 1)], hprime := hprime_2722, heq := rfl },
  { C := 125067215, D := 65691648, P := 214267017743, Q := 203966804160, lo := 517037, hi := 1034071, k := 51829654715615, N0 := 718122357657034523495001116702371447585, pe := [(5, 1), (7, 1), (23, 1), (892077462927993196888200144971889997, 1)], hprime := hprime_2723, heq := rfl },
  { C := 125067215, D := 65691648, P := 10990006007, Q := 10461696000, lo := 517096, hi := 1034189, k := 2658101255495, N0 := 1889224885553506149152749828216824505, pe := [(5, 1), (7, 1), (53977853872957318547221423663337843, 1)], hprime := hprime_2724, heq := rfl },
  { C := 125067215, D := 65691648, P := 20432071651, Q := 19449864000, lo := 517181, hi := 1034358, k := 4941000722035, N0 := 6529991315440517192642507093856237965, pe := [(5, 1), (7, 1), (29, 1), (37, 1), (174991, 1), (3052421, 1), (325525257906912269533, 1)], hprime := hprime_2725, heq := rfl },
  { C := 125067215, D := 65691648, P := 214243150249, Q := 203944083840, lo := 517274, hi := 1034545, k := 51800130550105, N0 := 717962380682407833951316691261268592295, pe := [(5, 1), (7, 1), (23, 1), (2357, 1), (8863, 1), (89443, 1), (477330427423807802971963, 1)], hprime := hprime_2726, heq := rfl },
  { C := 125067215, D := 65691648, P := 15104719349, Q := 14378582400, lo := 5173031, hi := 10346059, k := 365183547365, N0 := 3568719079799026232781272314789316635, pe := [(5, 1), (7, 1), (13, 1), (947, 1), (18793, 1), (48840289, 1), (9023533775385099463, 1)], hprime := hprime_2727, heq := rfl },
  { C := 125067215, D := 65691648, P := 92838386449, Q := 88375472640, lo := 517364, hi := 1034726, k := 22442730851905, N0 := 134816474198397958776178824574238978495, pe := [(5, 1), (7, 2), (13, 1), (101, 1), (167, 1), (5891579, 1), (72653832767, 1), (5862804978817, 1)], hprime := hprime_2728, heq := rfl },
  { C := 125067215, D := 65691648, P := 140060313241, Q := 133327353600, lo := 517430, hi := 1034858, k := 33853845971785, N0 := 306844246248710248899172608367349292215, pe := [(5, 1), (7, 1), (47, 1), (109, 1), (20249, 1), (84512705208297090200862954487, 1)], hprime := hprime_2729, heq := rfl },
  { C := 125067215, D := 65691648, P := 214226102039, Q := 203927855040, lo := 517444, hi := 1034884, k := 51779041860455, N0 := 717848122325704595386959689092885537945, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (1063, 1), (61613, 1), (282299, 1), (3710038156901974804033, 1)], hprime := hprime_2730, heq := rfl },
  { C := 125067215, D := 65691648, P := 92834941547, Q := 88372193280, lo := 517549, hi := 1035095, k := 22433904369275, N0 := 134806469172439380888156996986744693125, pe := [(5, 4), (7, 1), (1470419, 1), (234509161, 1), (89357653903714061993, 1)], hprime := hprime_2731, heq := rfl },
  { C := 125067215, D := 65691648, P := 214212463471, Q := 203914872000, lo := 517579, hi := 1035156, k := 51762170908735, N0 := 717756722186874356915581782674764771265, pe := [(5, 1), (7, 1), (23, 1), (11311, 1), (78827977842365767937173430654243, 1)], hprime := hprime_2732, heq := rfl },
  { C := 125067215, D := 65691648, P := 214195415261, Q := 203898643200, lo := 517749, hi := 1035495, k := 51741082219085, N0 := 717642480196501999301494018797845908915, pe := [(5, 1), (7, 1), (23, 1), (7043, 1), (126576933389039996419773479997821, 1)], hprime := hprime_2733, heq := rfl },
  { C := 125067215, D := 65691648, P := 214192005619, Q := 203895397440, lo := 517783, hi := 1035563, k := 51736864481155, N0 := 717619632889516253175361081908559749245, pe := [(5, 1), (7, 1), (23, 1), (891452960111200314503554139016844409, 1)], hprime := hprime_2734, heq := rfl },
  { C := 125067215, D := 65691648, P := 10988876539, Q := 10460620800, lo := 517803, hi := 1035603, k := 2654198587915, N0 := 1888836580612995831277363435152580085, pe := [(5, 1), (7, 1), (23, 2), (683, 1), (13685641, 1), (10914021915144731563613, 1)], hprime := hprime_2735, heq := rfl },
  { C := 125067215, D := 65691648, P := 214171547767, Q := 203875922880, lo := 517987, hi := 1035971, k := 51711558053575, N0 := 717482556685222854195355771775526080825, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (10607, 1), (357565027957080964094679975457, 1)], hprime := hprime_2736, heq := rfl },
  { C := 125067215, D := 65691648, P := 214161318841, Q := 203866185600, lo := 518089, hi := 1036175, k := 51698904839785, N0 := 717414023492975418990433888196448504215, pe := [(5, 1), (7, 1), (23, 1), (251, 1), (557, 1), (342364388036551, 1), (18619005518085059, 1)], hprime := hprime_2737, heq := rfl },
  { C := 125067215, D := 65691648, P := 92824606841, Q := 88362355200, lo := 518103, hi := 1036203, k := 22407424921385, N0 := 134776456322131001979593277050573926615, pe := [(5, 1), (7, 1), (17, 1), (599, 1), (357989889101147, 1), (1056329684611001089, 1)], hprime := hprime_2738, heq := rfl },
  { C := 125067215, D := 65691648, P := 140029499527, Q := 133298020800, lo := 518151, hi := 1036300, k := 33799294849495, N0 := 306709246856935077685361064771432574505, pe := [(5, 1), (7, 1), (32377, 1), (270658842350111920442078428488859, 1)], hprime := hprime_2739, heq := rfl },
  { C := 125067215, D := 65691648, P := 214154499557, Q := 203859694080, lo := 518157, hi := 1036311, k := 51690469363925, N0 := 717368336516625004514960325620559474475, pe := [(5, 2), (7, 1), (23, 1), (7489, 1), (23798659118811109445487678429251, 1)], hprime := hprime_2740, heq := rfl },
  { C := 125067215, D := 65691648, P := 6858305941, Q := 6528614400, lo := 518427, hi := 1036852, k := 1654526238085, N0 := 735735149855912058567435724386017915, pe := [(5, 1), (7, 1), (23, 1), (2026516673, 1), (450998859309924330386911, 1)], hprime := hprime_2741, heq := rfl },
  { C := 125067215, D := 65691648, P := 8097699499, Q := 7708428000, lo := 518467, hi := 1036932, k := 1953371862715, N0 := 1025678160797649029297565833554217285, pe := [(5, 1), (7, 1), (13, 1), (383, 1), (1019, 1), (5775994270835301786626589751, 1)], hprime := hprime_2742, heq := rfl },
  { C := 125067215, D := 65691648, P := 92817717037, Q := 88355796480, lo := 518473, hi := 1036943, k := 22389771956125, N0 := 134756449611564878336802266115053490275, pe := [(5, 2), (7, 1), (208062409, 1), (17784456634709, 1), (208102495510033, 1)], hprime := hprime_2743, heq := rfl },
  { C := 125067215, D := 65691648, P := 214120403137, Q := 203827236480, lo := 518498, hi := 1036992, k := 51648291984625, N0 := 717139923456647440071284830463066581775, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (97, 1), (661, 1), (1234243, 1), (5033863, 1), (26309575211907311, 1)], hprime := hprime_2744, heq := rfl },
  { C := 125067215, D := 65691648, P := 214110174211, Q := 203817499200, lo := 518600, hi := 1037197, k := 51635638770835, N0 := 717071406630730885816632185175453197165, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (9655695153701, 1), (4855448790220704116887, 1)], hprime := hprime_2745, heq := rfl },
  { C := 125067215, D := 65691648, P := 10292559517, Q := 9797760000, lo := 5186306, hi := 10372610, k := 248204024845, N0 := 1657043142848006751672126473024775155, pe := [(5, 1), (7, 1), (47344089795657335762060756372136433, 1)], hprime := hprime_2746, heq := rfl },
  { C := 125067215, D := 65691648, P := 29554172147, Q := 28133448000, lo := 518845, hi := 1037688, k := 7124028747395, N0 := 13662349550010246855216696360039092605, pe := [(5, 1), (7, 1), (3447221, 1), (44900559629, 1), (2521949973421233167, 1)], hprime := hprime_2747, heq := rfl },
  { C := 125067215, D := 65691648, P := 92807382331, Q := 88345958400, lo := 519029, hi := 1038055, k := 22363292508235, N0 := 134726442330174886316992953244662947765, pe := [(5, 1), (7, 1), (13037, 1), (3547984534096567, 1), (83219559714538901, 1)], hprime := hprime_2748, heq := rfl },
  { C := 125067215, D := 65691648, P := 84877217927, Q := 80796871680, lo := 5191572, hi := 10383141, k := 2044729493975, N0 := 112685831528316152738209404268465616425, pe := [(5, 2), (7, 1), (2441, 1), (4359748330843921, 1), (60506504696851391, 1)], hprime := hprime_2749, heq := rfl },
  { C := 125067215, D := 65691648, P := 139984990829, Q := 133255651200, lo := 519197, hi := 1038391, k := 33720498783965, N0 := 306514300175425480359669801767273888035, pe := [(5, 1), (7, 1), (487, 1), (12889, 1), (221581, 1), (6296540392380190198895147, 1)], hprime := hprime_2750, heq := rfl },
  { C := 125067215, D := 65691648, P := 214041981371, Q := 203752584000, lo := 519283, hi := 1038563, k := 51551284012235, N0 := 716614711441422804531435101192180947765, pe := [(5, 1), (7, 1), (23, 1), (227, 1), (2693774089222759, 1), (1455803673101362061, 1)], hprime := hprime_2751, heq := rfl },
  { C := 125067215, D := 65691648, P := 139978143337, Q := 133249132800, lo := 519358, hi := 1038714, k := 33708376312345, N0 := 306484313878963524242527657572105991655, pe := [(5, 1), (7, 1), (277, 1), (1677083, 1), (18849762463414134183839171963, 1)], hprime := hprime_2752, heq := rfl },
  { C := 125067215, D := 65691648, P := 52887463043, Q := 50345064000, lo := 519418, hi := 1038834, k := 12734447508755, N0 := 43751531913507815002262780242673771245, pe := [(5, 1), (7, 1), (4017741597930283, 1), (311130952175052562829, 1)], hprime := hprime_2753, heq := rfl },
  { C := 125067215, D := 65691648, P := 214021523519, Q := 203733109440, lo := 519489, hi := 1038974, k := 51525977584655, N0 := 716477731252937240459675989035737205745, pe := [(5, 1), (7, 1), (23, 1), (890034448761412721067920483274207709, 1)], hprime := hprime_2754, heq := rfl },
  { C := 125067215, D := 65691648, P := 139964448353, Q := 133236096000, lo := 519681, hi := 1039360, k := 33684131369105, N0 := 306424345686594305246922424656916950895, pe := [(5, 1), (7, 1), (3671, 1), (630583, 1), (55541561, 1), (7398060499, 1), (9204339311, 1)], hprime := hprime_2755, heq := rfl },
  { C := 125067215, D := 65691648, P := 214001065667, Q := 203713634880, lo := 519694, hi := 1039385, k := 51500671157075, N0 := 716340764157516381148132267512464817325, pe := [(5, 2), (7, 1), (23, 1), (587, 1), (1547213, 1), (195959162251978594520784923, 1)], hprime := hprime_2756, heq := rfl },
  { C := 125067215, D := 65691648, P := 32487652529, Q := 30925910400, lo := 519820, hi := 1039637, k := 7816462941665, N0 := 16509140236750469131259832684658082335, pe := [(5, 1), (7, 1), (17, 1), (23, 2), (151, 1), (193, 1), (984125218481, 1), (1828804163285699, 1)], hprime := hprime_2757, heq := rfl },
  { C := 125067215, D := 65691648, P := 20807453137, Q := 19807200000, lo := 519902, hi := 1039800, k := 5005443596545, N0 := 6772135574175003666594715049852403455, pe := [(5, 1), (7, 1), (193489587833571533331277572852925813, 1)], hprime := hprime_2758, heq := rfl },
  { C := 125067215, D := 65691648, P := 213970378889, Q := 203684423040, lo := 520003, hi := 1040003, k := 51462711515705, N0 := 716135338063881413606220542664752522695, pe := [(5, 1), (7, 1), (23, 1), (739, 1), (332251, 1), (3623168143907677310196406891, 1)], hprime := hprime_2759, heq := rfl },
  { C := 125067215, D := 65691648, P := 52883968777, Q := 50341737600, lo := 520008, hi := 1040013, k := 12719168783545, N0 := 43745750695943082906852869175304944455, pe := [(5, 1), (7, 1), (23, 1), (349, 1), (2957, 1), (301813, 1), (15863548829, 1), (10998284503571, 1)], hprime := hprime_2760, heq := rfl },
  { C := 125067215, D := 65691648, P := 213966969247, Q := 203681177280, lo := 520037, hi := 1040071, k := 51458493777775, N0 := 716112514760847626207149155269613844625, pe := [(5, 3), (7, 1), (23, 1), (35583230547122863414019833802216837, 1)], hprime := hprime_2761, heq := rfl },
  { C := 125067215, D := 65691648, P := 139943905877, Q := 133216540800, lo := 520167, hi := 1040330, k := 33647763954245, N0 := 306334404399427209850212213972000269755, pe := [(5, 1), (7, 1), (29, 1), (172179245603777, 1), (1752866867992506494621, 1)], hprime := hprime_2762, heq := rfl },
  { C := 125067215, D := 65691648, P := 213949921037, Q := 203664948480, lo := 520209, hi := 1040415, k := 51437405088125, N0 := 715998403701122316195215297724408518275, pe := [(5, 2), (7, 1), (23, 1), (24473, 1), (56857, 1), (127842430374011312234782411, 1)], hprime := hprime_2763, heq := rfl },
  { C := 125067215, D := 65691648, P := 10984923401, Q := 10456857600, lo := 520294, hi := 1040586, k := 2640539251385, N0 := 1887477827608903902071376205091212615, pe := [(5, 1), (7, 1), (10271, 1), (5250505104827472362049532539859, 1)], hprime := hprime_2764, heq := rfl },
  { C := 125067215, D := 65691648, P := 22983055079, Q := 21878216640, lo := 520557, hi := 1041111, k := 5521843110455, N0 := 8262344673618794702538584490492607945, pe := [(5, 1), (7, 1), (17, 1), (41, 1), (34919, 1), (9699306596735174565988469389, 1)], hprime := hprime_2765, heq := rfl },
  { C := 125067215, D := 65691648, P := 139923363401, Q := 133196985600, lo := 520653, hi := 1041303, k := 33611396539385, N0 := 306244476313924194169539169712523844615, pe := [(5, 1), (7, 1), (17, 1), (5087, 1), (6701327806868887, 1), (15098322514196693, 1)], hprime := hprime_2766, heq := rfl },
  { C := 125067215, D := 65691648, P := 213905595691, Q := 203622753600, lo := 520656, hi := 1041309, k := 51382574495035, N0 := 715701757498296800634887287664681568965, pe := [(5, 1), (7, 1), (23, 1), (47097541, 1), (1053734189, 1), (17914591074699697537, 1)], hprime := hprime_2767, heq := rfl },
  { C := 125067215, D := 65691648, P := 92772933311, Q := 88313164800, lo := 520892, hi := 1041781, k := 22275027681935, N0 := 134626442190854589435564340961742110065, pe := [(5, 1), (7, 1), (22859, 1), (168269380851374062651864962174001, 1)], hprime := hprime_2768, heq := rfl },
  { C := 125067215, D := 65691648, P := 2291043551, Q := 2180908800, lo := 520924, hi := 1041845, k := 550052124335, N0 := 82102140833190516874579929915107665, pe := [(5, 1), (7, 1), (277, 1), (18049, 1), (469195159742016350336775503, 1)], hprime := hprime_2769, heq := rfl },
  { C := 125067215, D := 65691648, P := 213874908913, Q := 203593541760, lo := 520966, hi := 1041930, k := 51344614853665, N0 := 715496423056114766414483297249168749535, pe := [(5, 1), (7, 1), (23, 1), (971, 1), (915360898422084892202420885491897, 1)], hprime := hprime_2770, heq := rfl },
  { C := 125067215, D := 65691648, P := 18472698133, Q := 17584680960, lo := 520979, hi := 1041955, k := 4434603234565, N0 := 5337629913291847244260846491174480635, pe := [(5, 1), (7, 1), (719, 1), (13527744242993, 1), (15679280871337045783, 1)], hprime := hprime_2771, heq := rfl },
  { C := 125067215, D := 65691648, P := 139906244671, Q := 133180689600, lo := 521059, hi := 1042115, k := 33581090360335, N0 := 306169546327276186440951134960171463665, pe := [(5, 1), (7, 1), (30047321, 1), (291130824063698140334756000339, 1)], hprime := hprime_2772, heq := rfl },
  { C := 125067215, D := 65691648, P := 69822005381, Q := 66465530880, lo := 521071, hi := 1042139, k := 16758687496565, N0 := 76255720343446000186877580785085482635, pe := [(5, 1), (7, 1), (2178734866955600005339359451002442361, 1)], hprime := hprime_2773, heq := rfl },
  { C := 125067215, D := 65691648, P := 213854451061, Q := 203574067200, lo := 521173, hi := 1042344, k := 51319308426085, N0 := 715359549794324291217816541930291061915, pe := [(5, 1), (7, 1), (23, 1), (1204529, 1), (339837392987, 1), (2170901281141988861, 1)], hprime := hprime_2774, heq := rfl },
  { C := 125067215, D := 65691648, P := 92766043507, Q := 88306606080, lo := 521267, hi := 1042530, k := 22257374716675, N0 := 134606446618125239570282144157782121725, pe := [(5, 2), (7, 2), (17, 1), (24527, 1), (118347394878287, 1), (2226782072176357, 1)], hprime := hprime_2775, heq := rfl },
  { C := 125067215, D := 65691648, P := 213833993209, Q := 203554592640, lo := 521381, hi := 1042758, k := 51294001998505, N0 := 715222689625598520781365177244584727895, pe := [(5, 1), (7, 1), (23, 1), (1039, 1), (69401, 1), (726611, 1), (1421022289, 1), (11933319516719, 1)], hprime := hprime_2776, heq := rfl },
  { C := 125067215, D := 65691648, P := 13356924407, Q := 12714832032, lo := 521401, hi := 1042799, k := 3203901520967, N0 := 2790620159748347447926568596347454393, pe := [(7, 1), (17, 1), (23, 1), (41, 1), (29819, 1), (673968382361, 1), (1237398186093131, 1)], hprime := hprime_2777, heq := rfl },
  { C := 125067215, D := 65691648, P := 213823764283, Q := 203544855360, lo := 521484, hi := 1042966, k := 51281348784715, N0 := 715154264451134899848220266389170818485, pe := [(5, 1), (7, 1), (23, 2), (1409, 1), (6514401253, 1), (4208143275026267630987, 1)], hprime := hprime_2778, heq := rfl },
  { C := 125067215, D := 65691648, P := 11135554039, Q := 10600228800, lo := 5216892, hi := 10433781, k := 266958393415, N0 := 1939593415160458155194881877248454585, pe := [(5, 1), (7, 1), (73, 1), (883, 1), (859724083818710079361579510009, 1)], hprime := hprime_2779, heq := rfl },
  { C := 125067215, D := 65691648, P := 44928850871, Q := 42769036800, lo := 521743, hi := 1043483, k := 10769942998535, N0 := 31574640348935669147917087928202793465, pe := [(5, 1), (7, 1), (258253, 1), (562973, 1), (6204937710889780023776971, 1)], hprime := hprime_2780, heq := rfl },
  { C := 125067215, D := 65691648, P := 213796487147, Q := 203518889280, lo := 521761, hi := 1043519, k := 51247606881275, N0 := 714971813321866549844541537104165381125, pe := [(5, 3), (7, 1), (23, 1), (67, 1), (7523, 1), (14723, 1), (68488727, 1), (69899128504461869, 1)], hprime := hprime_2781, heq := rfl },
  { C := 125067215, D := 65691648, P := 139872007211, Q := 133148097600, lo := 521874, hi := 1043744, k := 33520478002235, N0 := 306019713857447003725519162175133901765, pe := [(5, 1), (7, 1), (3315311063, 1), (2637285078165546859667492833, 1)], hprime := hprime_2782, heq := rfl },
  { C := 125067215, D := 65691648, P := 213782848579, Q := 203505906240, lo := 521900, hi := 1043796, k := 51230735929555, N0 := 714880596485942178016179099550443564845, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (283, 1), (13391059568912497, 1), (18025731562425383, 1)], hprime := hprime_2783, heq := rfl },
  { C := 125067215, D := 65691648, P := 2171021053, Q := 2066656000, lo := 521988, hi := 1043974, k := 520173098605, N0 := 73725183139329978487224885758421395, pe := [(5, 1), (17, 1), (393464547511307, 1), (2204404694763250741, 1)], hprime := hprime_2784, heq := rfl },
  { C := 125067215, D := 65691648, P := 92752263899, Q := 88293488640, lo := 522017, hi := 1044031, k := 22222068786155, N0 := 134566459927801249350721276202486324245, pe := [(5, 1), (7, 1), (173, 1), (227219, 1), (97808823687558962248861198961, 1)], hprime := hprime_2785, heq := rfl },
  { C := 125067215, D := 65691648, P := 139865159719, Q := 133141579200, lo := 522037, hi := 1044071, k := 33508355530615, N0 := 305989751764035860421111823093273141385, pe := [(5, 1), (7, 1), (17, 1), (397, 1), (2129, 1), (32293627, 1), (91206428683, 1), (206576764951, 1)], hprime := hprime_2786, heq := rfl },
  { C := 125067215, D := 65691648, P := 69811607207, Q := 66455632320, lo := 522077, hi := 1044151, k := 16723912308215, N0 := 76233009135394960052125229868708645385, pe := [(5, 1), (7, 1), (2178085975296998858632149424820247011, 1)], hprime := hprime_2787, heq := rfl },
  { C := 125067215, D := 65691648, P := 213762390727, Q := 203486431680, lo := 522108, hi := 1044212, k := 51205429501975, N0 := 714743782142942874240481602080836968425, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (70327, 1), (87069171423515692806422458499, 1)], hprime := hprime_2788, heq := rfl },
  { C := 125067215, D := 65691648, P := 139861735973, Q := 133138320000, lo := 522119, hi := 1044234, k := 33502294294805, N0 := 305974771267399625423743035486736105195, pe := [(5, 1), (7, 1), (19, 1), (43, 1), (8501, 1), (849931, 1), (8058019, 1), (183786473619984229, 1)], hprime := hprime_2789, heq := rfl },
  { C := 125067215, D := 65691648, P := 213755571443, Q := 203479940160, lo := 522177, hi := 1044351, k := 51196994026115, N0 := 714698180271513040706408078620561737085, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (278177, 1), (40399732126851381443085462359, 1)], hprime := hprime_2790, heq := rfl },
  { C := 125067215, D := 65691648, P := 12748320467, Q := 12135463872, lo := 5223130, hi := 10446256, k := 305257092707, N0 := 2542102078571529094694355427256330653, pe := [(7, 1), (17, 1), (23, 1), (41, 1), (397, 1), (769, 1), (267972763843, 1), (276902469863891, 1)], hprime := hprime_2791, heq := rfl },
  { C := 125067215, D := 65691648, P := 213735113591, Q := 203460465600, lo := 522385, hi := 1044767, k := 51171687598535, N0 := 714561383385933343277664435328516945465, pe := [(5, 1), (7, 1), (23, 1), (43880861447, 1), (20228725306065574440444179, 1)], hprime := hprime_2792, heq := rfl },
  { C := 125067215, D := 65691648, P := 34835552461, Q := 33160942080, lo := 522420, hi := 1044836, k := 8339651829565, N0 := 18981616482249965003722757625493053635, pe := [(5, 1), (7, 1), (59, 1), (674371, 1), (13630577372246518104127297649, 1)], hprime := hprime_2793, heq := rfl },
  { C := 125067215, D := 65691648, P := 10981534997, Q := 10453632000, lo := 522450, hi := 1044898, k := 2628831248645, N0 := 1886313571294922665956934473955311355, pe := [(5, 1), (7, 1), (827, 1), (6679, 1), (9757282787224991509481519341, 1)], hprime := hprime_2794, heq := rfl },
  { C := 125067215, D := 65691648, P := 139841193497, Q := 133118764800, lo := 522609, hi := 1045215, k := 33465926879945, N0 := 305884895988552928607218656929020704055, pe := [(5, 1), (7, 1), (38453, 1), (122403148275973, 1), (1856808742820440117, 1)], hprime := hprime_2795, heq := rfl },
  { C := 125067215, D := 65691648, P := 213704426813, Q := 203431253760, lo := 522698, hi := 1045393, k := 51133727957165, N0 := 714356212607060118559952827827646046035, pe := [(5, 1), (7, 1), (23, 1), (1093, 1), (788897, 1), (12862625301467, 1), (80010845676241, 1)], hprime := hprime_2796, heq := rfl },
  { C := 125067215, D := 65691648, P := 29546986159, Q := 28126607040, lo := 522856, hi := 1045709, k := 7067662326655, N0 := 13655706255988942181751721936318063745, pe := [(5, 1), (7, 1), (1226803, 1), (318032345768145617552328448969, 1)], hprime := hprime_2797, heq := rfl },
  { C := 125067215, D := 65691648, P := 213680559319, Q := 203408533440, lo := 522942, hi := 1045880, k := 51104203791655, N0 := 714196655701592706739845518534124118745, pe := [(5, 1), (7, 1), (23, 1), (354224747, 1), (524433331, 1), (860257253, 1), (5551679729, 1)], hprime := hprime_2798, heq := rfl },
  { C := 125067215, D := 65691648, P := 52866497447, Q := 50325105600, lo := 522977, hi := 1045952, k := 12642775157495, N0 := 43716850337864774746916655563050890505, pe := [(5, 1), (7, 1), (41, 1), (227, 1), (134205744793825767845758662644249, 1)], hprime := hprime_2799, heq := rfl }]
