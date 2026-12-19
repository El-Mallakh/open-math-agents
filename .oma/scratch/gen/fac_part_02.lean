-- fac_part_02.lean (t387): gap-table entries 800..1199 (400 entries).
-- hprime_800.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (179, 1), (797, 1), (6512533, 1), (53857044776663641432013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP179
  · exact FacP0.primeP797
  · exact FacP7.primeP6512533
  · exact FacP24.primeP53857044776663641432013

private theorem hprime_801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (37, 1), (117851, 1), (38187874164791797423161987503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP3.primeP117851
  · exact FacP28.primeP38187874164791797423161987503

private theorem hprime_802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (193, 1), (2221257042692596462046037620375689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP193
  · exact FacP30.primeP2221257042692596462046037620375689

private theorem hprime_803 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (233, 1), (3122381, 1), (11750059, 1), (15812769225765729433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP7.primeP3122381
  · exact FacP8.primeP11750059
  · exact FacP22.primeP15812769225765729433

private theorem hprime_804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1019, 1), (663190011858642319046073333021187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1019
  · exact FacP30.primeP663190011858642319046073333021187

private theorem hprime_805 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (11087, 1), (496419412690867, 1), (24555432671264773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11087
  · exact FacP18.primeP496419412690867
  · exact FacP20.primeP24555432671264773

private theorem hprime_806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (29, 1), (59, 1), (331, 1), (313883, 1), (223574440680758138581739, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP59
  · exact FacP0.primeP331
  · exact FacP4.primeP313883
  · exact FacP25.primeP223574440680758138581739

private theorem hprime_807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5443, 1), (227231, 1), (24652541, 1), (36201167, 1), (6600828167489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5443
  · exact FacP4.primeP227231
  · exact FacP8.primeP24652541
  · exact FacP9.primeP36201167
  · exact FacP16.primeP6600828167489

private theorem hprime_808 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (23, 1), (1657, 1), (3801067, 1), (104946722753, 1), (2453836061671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP1657
  · exact FacP7.primeP3801067
  · exact FacP14.primeP104946722753
  · exact FacP16.primeP2453836061671

private theorem hprime_809 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (197597, 1), (139648898975461, 1), (4895913167550917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP197597
  · exact FacP18.primeP139648898975461
  · exact FacP19.primeP4895913167550917

private theorem hprime_810 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (66069919, 1), (150669465923, 1), (38752988499077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP9.primeP66069919
  · exact FacP14.primeP150669465923
  · exact FacP17.primeP38752988499077

private theorem hprime_811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (14101877, 1), (122824233523997, 1), (389967864373453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP14101877
  · exact FacP18.primeP122824233523997
  · exact FacP18.primeP389967864373453

private theorem hprime_812 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (13, 1), (23, 1), (251, 1), (1655827393729170234186902317681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP251
  · exact FacP28.primeP1655827393729170234186902317681

private theorem hprime_813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (49312423381056867235346727093788683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP49312423381056867235346727093788683

private theorem hprime_814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (127, 1), (7547, 1), (2096530961353, 1), (3624484108520669893, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP127
  · exact FacP0.primeP7547
  · exact FacP16.primeP2096530961353
  · exact FacP21.primeP3624484108520669893

private theorem hprime_815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (719, 1), (1227299, 1), (1209684435608741037970439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP719
  · exact FacP6.primeP1227299
  · exact FacP25.primeP1209684435608741037970439

private theorem hprime_816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (1321, 1), (129461, 1), (2388091567749379350707921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP1321
  · exact FacP3.primeP129461
  · exact FacP25.primeP2388091567749379350707921

private theorem hprime_817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (701, 1), (6299, 1), (7907, 1), (1966009, 1), (8538469028132291971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP701
  · exact FacP0.primeP6299
  · exact FacP0.primeP7907
  · exact FacP6.primeP1966009
  · exact FacP22.primeP8538469028132291971

private theorem hprime_818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (97784012657, 1), (504245222137670789399461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP97784012657
  · exact FacP25.primeP504245222137670789399461

private theorem hprime_819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (277, 1), (36899, 1), (30976579577070327431248828331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP277
  · exact FacP2.primeP36899
  · exact FacP28.primeP30976579577070327431248828331

private theorem hprime_820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (563, 1), (92419, 1), (997981756631447509233050953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP563
  · exact FacP3.primeP92419
  · exact FacP27.primeP997981756631447509233050953

private theorem hprime_821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (59, 1), (8392827503889227676495721857239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP47
  · exact FacP0.primeP59
  · exact FacP29.primeP8392827503889227676495721857239

private theorem hprime_822 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (79861, 1), (3512819, 1), (501237089, 1), (6801827894149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP3.primeP79861
  · exact FacP7.primeP3512819
  · exact FacP11.primeP501237089
  · exact FacP16.primeP6801827894149

private theorem hprime_823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (937, 1), (77929, 1), (3815459, 1), (7796231, 1), (23924983, 1), (140108327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP937
  · exact FacP3.primeP77929
  · exact FacP7.primeP3815459
  · exact FacP7.primeP7796231
  · exact FacP8.primeP23924983
  · exact FacP10.primeP140108327

private theorem hprime_824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (241, 1), (701, 1), (3359, 1), (967459, 1), (885142845065964761867, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP241
  · exact FacP0.primeP701
  · exact FacP0.primeP3359
  · exact FacP5.primeP967459
  · exact FacP23.primeP885142845065964761867

private theorem hprime_825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (659, 1), (4217, 1), (58732903, 1), (1130019211, 1), (3658779944993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP659
  · exact FacP0.primeP4217
  · exact FacP9.primeP58732903
  · exact FacP11.primeP1130019211
  · exact FacP16.primeP3658779944993

private theorem hprime_826 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8667133751, 1), (5996535943921, 1), (12981868238447, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP8667133751
  · exact FacP16.primeP5996535943921
  · exact FacP16.primeP12981868238447

private theorem hprime_827 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (313, 1), (116639, 1), (32403689728809977404169501, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP313
  · exact FacP3.primeP116639
  · exact FacP26.primeP32403689728809977404169501

private theorem hprime_828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (461, 1), (7698151, 1), (53101589, 1), (25317720717426373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP461
  · exact FacP7.primeP7698151
  · exact FacP9.primeP53101589
  · exact FacP20.primeP25317720717426373

private theorem hprime_829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (413173750270424119, 1), (17617186204339768933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP413173750270424119
  · exact FacP22.primeP17617186204339768933

private theorem hprime_830 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (8167, 1), (41659, 1), (73771, 1), (5375741591545482594557, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP8167
  · exact FacP2.primeP41659
  · exact FacP3.primeP73771
  · exact FacP24.primeP5375741591545482594557

private theorem hprime_831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (853, 1), (611101, 1), (86482331761280494043017471, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP853
  · exact FacP5.primeP611101
  · exact FacP26.primeP86482331761280494043017471

private theorem hprime_832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (4545899, 1), (211451181944102187466288781, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP7.primeP4545899
  · exact FacP26.primeP211451181944102187466288781

private theorem hprime_833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (42937, 1), (6719177, 1), (179817214196405107044197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP2.primeP42937
  · exact FacP7.primeP6719177
  · exact FacP25.primeP179817214196405107044197

private theorem hprime_834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (113, 1), (32198269, 1), (43633577069, 1), (431263055314193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP113
  · exact FacP9.primeP32198269
  · exact FacP14.primeP43633577069
  · exact FacP18.primeP431263055314193

private theorem hprime_835 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (79, 1), (2094605028100591, 1), (814944011582594441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP19.primeP2094605028100591
  · exact FacP21.primeP814944011582594441

private theorem hprime_836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (1873, 1), (6485863, 1), (153850393, 1), (246713092259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP0.primeP1873
  · exact FacP7.primeP6485863
  · exact FacP10.primeP153850393
  · exact FacP14.primeP246713092259

private theorem hprime_837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (3440869031, 1), (121515150939620268017851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP12.primeP3440869031
  · exact FacP25.primeP121515150939620268017851

private theorem hprime_838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1164826698768691795468659553287808757, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP1164826698768691795468659553287808757

private theorem hprime_839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (2591, 1), (7193, 1), (47449001, 1), (54756851290385367317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP2591
  · exact FacP0.primeP7193
  · exact FacP9.primeP47449001
  · exact FacP22.primeP54756851290385367317

private theorem hprime_840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (263, 1), (14503, 1), (34157, 1), (443189, 1), (4670205337022976899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP263
  · exact FacP1.primeP14503
  · exact FacP2.primeP34157
  · exact FacP5.primeP443189
  · exact FacP22.primeP4670205337022976899

private theorem hprime_841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (367823, 1), (2120207, 1), (55512299, 1), (168046648467640333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP367823
  · exact FacP6.primeP2120207
  · exact FacP9.primeP55512299
  · exact FacP20.primeP168046648467640333

private theorem hprime_842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (23, 1), (658199, 1), (6059988366983327871716729077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP5.primeP658199
  · exact FacP27.primeP6059988366983327871716729077

private theorem hprime_843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (9603096515399, 1), (733106011232428743479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP9603096515399
  · exact FacP23.primeP733106011232428743479

private theorem hprime_844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2317892336961633821, 1), (3138313591818832439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP21.primeP2317892336961633821
  · exact FacP21.primeP3138313591818832439

private theorem hprime_845 : ∀ q e, (q, e) ∈ [(5, 1), (23, 2), (1523, 1), (33053, 1), (50627, 1), (525477801074920711379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP1523
  · exact FacP2.primeP33053
  · exact FacP2.primeP50627
  · exact FacP23.primeP525477801074920711379

private theorem hprime_846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (21817, 1), (95415911, 1), (1431481465290774671531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP1.primeP21817
  · exact FacP9.primeP95415911
  · exact FacP23.primeP1431481465290774671531

private theorem hprime_847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1239460249, 1), (255128647648507582960028771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP11.primeP1239460249
  · exact FacP26.primeP255128647648507582960028771

private theorem hprime_848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (673790502952418498126864604133745939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP673790502952418498126864604133745939

private theorem hprime_849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4639, 1), (330015614953, 1), (382756650782753369071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4639
  · exact FacP15.primeP330015614953
  · exact FacP23.primeP382756650782753369071

private theorem hprime_850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (44085677, 1), (201847421333, 1), (58225699762398923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP9.primeP44085677
  · exact FacP14.primeP201847421333
  · exact FacP20.primeP58225699762398923

private theorem hprime_851 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (12784231, 1), (74780805115841999463826507, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP8.primeP12784231
  · exact FacP26.primeP74780805115841999463826507

private theorem hprime_852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (229, 1), (96461826148784379777293650894129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP229
  · exact FacP29.primeP96461826148784379777293650894129

private theorem hprime_853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (152119485649, 1), (308786210261, 1), (14339664524737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP14.primeP152119485649
  · exact FacP15.primeP308786210261
  · exact FacP17.primeP14339664524737

private theorem hprime_854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (437681, 1), (647792051246302815942294960283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP437681
  · exact FacP28.primeP647792051246302815942294960283

private theorem hprime_855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (37, 1), (743, 1), (8353, 1), (9083049818585942549243291, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP37
  · exact FacP0.primeP743
  · exact FacP0.primeP8353
  · exact FacP26.primeP9083049818585942549243291

private theorem hprime_856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (811, 1), (24623927, 1), (364084019440318282637717429, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP811
  · exact FacP8.primeP24623927
  · exact FacP27.primeP364084019440318282637717429

private theorem hprime_857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (131, 1), (1058951, 1), (1739057, 1), (730227679, 1), (38060567059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP6.primeP1058951
  · exact FacP6.primeP1739057
  · exact FacP11.primeP730227679
  · exact FacP13.primeP38060567059

private theorem hprime_858 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (83, 1), (89, 1), (509, 1), (10531, 1), (37501, 1), (14279567, 1), (1885580437343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP83
  · exact FacP0.primeP89
  · exact FacP0.primeP509
  · exact FacP1.primeP10531
  · exact FacP2.primeP37501
  · exact FacP8.primeP14279567
  · exact FacP16.primeP1885580437343

private theorem hprime_859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (101, 1), (1799306602450538406047708072959571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP101
  · exact FacP30.primeP1799306602450538406047708072959571

private theorem hprime_860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (103, 1), (33820342091, 1), (2087090349464422385493523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP103
  · exact FacP13.primeP33820342091
  · exact FacP25.primeP2087090349464422385493523

private theorem hprime_861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (71, 1), (8011261, 1), (7203645299, 1), (12642917308764859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP7.primeP8011261
  · exact FacP12.primeP7203645299
  · exact FacP19.primeP12642917308764859

private theorem hprime_862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (462409, 1), (185986680900822897093891549359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP5.primeP462409
  · exact FacP28.primeP185986680900822897093891549359

private theorem hprime_863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (809, 1), (45657295212553, 1), (18231717801529651777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP809
  · exact FacP17.primeP45657295212553
  · exact FacP22.primeP18231717801529651777

private theorem hprime_864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (43, 1), (10103981, 1), (809890545444728691082871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP8.primeP10103981
  · exact FacP25.primeP809890545444728691082871

private theorem hprime_865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5243587, 1), (15055099, 1), (1887398896437332861047, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP5243587
  · exact FacP8.primeP15055099
  · exact FacP23.primeP1887398896437332861047

private theorem hprime_866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (307, 1), (19960531, 1), (874046549, 1), (707458326670087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP307
  · exact FacP8.primeP19960531
  · exact FacP11.primeP874046549
  · exact FacP18.primeP707458326670087

private theorem hprime_867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (285300139, 1), (6955029978656172677602967899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP285300139
  · exact FacP27.primeP6955029978656172677602967899

private theorem hprime_868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59621, 1), (1105902691, 1), (12888919752463140295277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP59621
  · exact FacP11.primeP1105902691
  · exact FacP24.primeP12888919752463140295277

private theorem hprime_869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (795661, 1), (15960981854892200563013687261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP795661
  · exact FacP27.primeP15960981854892200563013687261

private theorem hprime_870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1123, 1), (3049, 1), (52223, 1), (172993, 1), (21758056722951409123, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1123
  · exact FacP0.primeP3049
  · exact FacP2.primeP52223
  · exact FacP4.primeP172993
  · exact FacP22.primeP21758056722951409123

private theorem hprime_871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11510423, 1), (25962217969, 1), (24317197811010211579, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP11510423
  · exact FacP13.primeP25962217969
  · exact FacP22.primeP24317197811010211579

private theorem hprime_872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (67453, 1), (104761, 1), (280772714795154989911006907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP67453
  · exact FacP3.primeP104761
  · exact FacP27.primeP280772714795154989911006907

private theorem hprime_873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (23459, 1), (28685245368174616663887397993811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP23459
  · exact FacP29.primeP28685245368174616663887397993811

private theorem hprime_874 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (89, 1), (773, 1), (1505931326623158791849422360877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP0.primeP773
  · exact FacP28.primeP1505931326623158791849422360877

private theorem hprime_875 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (29, 1), (71, 1), (10181, 1), (24920617, 1), (402408329, 1), (640073774423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP71
  · exact FacP1.primeP10181
  · exact FacP8.primeP24920617
  · exact FacP10.primeP402408329
  · exact FacP15.primeP640073774423

private theorem hprime_876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (97, 1), (173, 2), (1361, 1), (136621525433, 1), (73305187161611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP173
  · exact FacP0.primeP1361
  · exact FacP14.primeP136621525433
  · exact FacP17.primeP73305187161611

private theorem hprime_877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (16189, 1), (20424707, 1), (22274255779, 1), (3971019415199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP16189
  · exact FacP8.primeP20424707
  · exact FacP13.primeP22274255779
  · exact FacP16.primeP3971019415199

private theorem hprime_878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (641, 1), (3598497644827, 1), (9040851382166997511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP641
  · exact FacP16.primeP3598497644827
  · exact FacP22.primeP9040851382166997511

private theorem hprime_879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (1481, 1), (3613, 1), (4517, 1), (592093353020260410315301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP1481
  · exact FacP0.primeP3613
  · exact FacP0.primeP4517
  · exact FacP25.primeP592093353020260410315301

private theorem hprime_880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (32411, 1), (328861761443, 1), (588288337533463627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP2.primeP32411
  · exact FacP15.primeP328861761443
  · exact FacP21.primeP588288337533463627

private theorem hprime_881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (47, 1), (4985137406542396095106009045696531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP47
  · exact FacP30.primeP4985137406542396095106009045696531

private theorem hprime_882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11503, 1), (742634587, 1), (773084552069399504147827, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP11503
  · exact FacP11.primeP742634587
  · exact FacP25.primeP773084552069399504147827

private theorem hprime_883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (31, 1), (8221, 1), (13669, 1), (1691493536838858040481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP8221
  · exact FacP1.primeP13669
  · exact FacP23.primeP1691493536838858040481

private theorem hprime_884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1303, 1), (23269, 1), (93479, 1), (237262688605513284317971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1303
  · exact FacP1.primeP23269
  · exact FacP3.primeP93479
  · exact FacP25.primeP237262688605513284317971

private theorem hprime_885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1723, 1), (1497336087661111, 1), (260604234789509581, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1723
  · exact FacP19.primeP1497336087661111
  · exact FacP21.primeP260604234789509581

private theorem hprime_886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (3299, 1), (203769901208929424260147762378363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3299
  · exact FacP29.primeP203769901208929424260147762378363

private theorem hprime_887 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (10340968737197317144078885411730647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP10340968737197317144078885411730647

private theorem hprime_888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (49232920353491865508174115211482593, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP49232920353491865508174115211482593

private theorem hprime_889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (257, 1), (4777268246437, 1), (20169444172265488091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP257
  · exact FacP16.primeP4777268246437
  · exact FacP22.primeP20169444172265488091

private theorem hprime_890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (131, 1), (337, 1), (332987, 1), (21740539, 1), (22715794642048966091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP131
  · exact FacP0.primeP337
  · exact FacP4.primeP332987
  · exact FacP8.primeP21740539
  · exact FacP22.primeP22715794642048966091

private theorem hprime_891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (431, 1), (34949, 1), (31954033899467, 1), (15081423450287741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP431
  · exact FacP2.primeP34949
  · exact FacP17.primeP31954033899467
  · exact FacP19.primeP15081423450287741

private theorem hprime_892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (443, 1), (1251872950693843, 1), (6121147793496067193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP443
  · exact FacP19.primeP1251872950693843
  · exact FacP22.primeP6121147793496067193

private theorem hprime_893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (79, 1), (27749, 1), (18028522299899667524832092861, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP1.primeP27749
  · exact FacP27.primeP18028522299899667524832092861

private theorem hprime_894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (30562839431, 1), (2239764933933749563783537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP13.primeP30562839431
  · exact FacP25.primeP2239764933933749563783537

private theorem hprime_895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (577, 1), (1164201166535168084786042881365241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP577
  · exact FacP30.primeP1164201166535168084786042881365241

private theorem hprime_896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (57559, 1), (4347859191458085262646699552887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP2.primeP57559
  · exact FacP29.primeP4347859191458085262646699552887

private theorem hprime_897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (1385568068567, 1), (144084431084821629124969, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP15.primeP1385568068567
  · exact FacP25.primeP144084431084821629124969

private theorem hprime_898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (797, 1), (2617163916713, 1), (7487462101999532273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP797
  · exact FacP16.primeP2617163916713
  · exact FacP22.primeP7487462101999532273

private theorem hprime_899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (90698812197841, 1), (37416047367406250488529, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP90698812197841
  · exact FacP24.primeP37416047367406250488529

private theorem hprime_900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (139, 1), (1970229516137741879550057802615457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP139
  · exact FacP30.primeP1970229516137741879550057802615457

private theorem hprime_901 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (983, 1), (73971459664283, 1), (1846753965110709043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP983
  · exact FacP17.primeP73971459664283
  · exact FacP21.primeP1846753965110709043

private theorem hprime_902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (53, 1), (149, 1), (43718707, 1), (6603650057, 1), (869522368852157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP9.primeP43718707
  · exact FacP12.primeP6603650057
  · exact FacP18.primeP869522368852157

private theorem hprime_903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (53, 2), (83, 1), (439, 1), (643, 1), (1001751311817106914564497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP439
  · exact FacP0.primeP643
  · exact FacP25.primeP1001751311817106914564497

private theorem hprime_904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (897445853, 1), (94802310620646699829283879, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP897445853
  · exact FacP26.primeP94802310620646699829283879

private theorem hprime_905 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (311, 1), (874583077, 1), (48883787699, 1), (51038101964921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP311
  · exact FacP11.primeP874583077
  · exact FacP14.primeP48883787699
  · exact FacP17.primeP51038101964921

private theorem hprime_906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (223, 1), (3671, 1), (1482688466565997, 1), (5975727883914083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP223
  · exact FacP0.primeP3671
  · exact FacP19.primeP1482688466565997
  · exact FacP19.primeP5975727883914083

private theorem hprime_907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (177355334016508064074003458607021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP29.primeP177355334016508064074003458607021

private theorem hprime_908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (349, 1), (1923003691918429622761841735290343, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP349
  · exact FacP30.primeP1923003691918429622761841735290343

private theorem hprime_909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (443, 1), (6287, 1), (38529167, 1), (5198520707298780643871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP443
  · exact FacP0.primeP6287
  · exact FacP9.primeP38529167
  · exact FacP24.primeP5198520707298780643871

private theorem hprime_910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (1373081, 1), (5432508883, 1), (3910979030716521587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1373081
  · exact FacP12.primeP5432508883
  · exact FacP21.primeP3910979030716521587

private theorem hprime_911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (193, 1), (20562355523, 1), (1827285543799598663070973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP193
  · exact FacP13.primeP20562355523
  · exact FacP25.primeP1827285543799598663070973

private theorem hprime_912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3213827, 1), (71595103793, 1), (468116968449889079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP3213827
  · exact FacP14.primeP71595103793
  · exact FacP21.primeP468116968449889079

private theorem hprime_913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (509, 1), (9323, 1), (102121290085273360569140541571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP509
  · exact FacP0.primeP9323
  · exact FacP28.primeP102121290085273360569140541571

private theorem hprime_914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (461, 1), (92467, 1), (81320991820687, 1), (193526247674537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP461
  · exact FacP3.primeP92467
  · exact FacP17.primeP81320991820687
  · exact FacP18.primeP193526247674537

private theorem hprime_915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71951300891, 1), (683811640546960285186727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP14.primeP71951300891
  · exact FacP25.primeP683811640546960285186727

private theorem hprime_916 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (89, 1), (3607, 1), (95851106980241512132558378099, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP0.primeP3607
  · exact FacP28.primeP95851106980241512132558378099

private theorem hprime_917 : ∀ q e, (q, e) ∈ [(23, 1), (4290695951, 1), (29944543494620807024927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP23
  · exact FacP12.primeP4290695951
  · exact FacP24.primeP29944543494620807024927

private theorem hprime_918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (11641190342797, 1), (99923863165413358146661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP16.primeP11641190342797
  · exact FacP24.primeP99923863165413358146661

private theorem hprime_919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 1), (79, 1), (991, 1), (1217, 1), (3330802591, 1), (37686337746875309, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP0.primeP79
  · exact FacP0.primeP991
  · exact FacP0.primeP1217
  · exact FacP12.primeP3330802591
  · exact FacP20.primeP37686337746875309

private theorem hprime_920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (101, 1), (35125354797053, 1), (11119360696720444213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP17.primeP35125354797053
  · exact FacP22.primeP11119360696720444213

private theorem hprime_921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (43, 1), (5888040889, 1), (10802886924626879333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP12.primeP5888040889
  · exact FacP22.primeP10802886924626879333

private theorem hprime_922 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (59, 1), (76667, 1), (2280683976717412121194754561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP3.primeP76667
  · exact FacP27.primeP2280683976717412121194754561

private theorem hprime_923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (250501, 1), (2676588804136310148942540047443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP250501
  · exact FacP28.primeP2676588804136310148942540047443

private theorem hprime_924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (2466827854229093, 1), (5128146982185919481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP19.primeP2466827854229093
  · exact FacP22.primeP5128146982185919481

private theorem hprime_925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (811, 1), (3677, 1), (2700186787, 1), (83250560216071352711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP811
  · exact FacP0.primeP3677
  · exact FacP12.primeP2700186787
  · exact FacP22.primeP83250560216071352711

private theorem hprime_926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (411054691, 1), (49133683852714886122593431, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP10.primeP411054691
  · exact FacP26.primeP49133683852714886122593431

private theorem hprime_927 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (97, 1), (853, 1), (218514511, 1), (1429149289, 1), (273072056161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP97
  · exact FacP0.primeP853
  · exact FacP10.primeP218514511
  · exact FacP11.primeP1429149289
  · exact FacP15.primeP273072056161

private theorem hprime_928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (71, 1), (283, 1), (16289887, 1), (63680086536741280573403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP71
  · exact FacP0.primeP283
  · exact FacP8.primeP16289887
  · exact FacP24.primeP63680086536741280573403

private theorem hprime_929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (197641, 1), (10416269, 1), (325580503715195619549773, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP4.primeP197641
  · exact FacP8.primeP10416269
  · exact FacP25.primeP325580503715195619549773

private theorem hprime_930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (552887, 1), (5226077, 1), (3759859971986242019587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP5.primeP552887
  · exact FacP7.primeP5226077
  · exact FacP24.primeP3759859971986242019587

private theorem hprime_931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (66125124215104873, 1), (109577107372740149369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP66125124215104873
  · exact FacP23.primeP109577107372740149369

private theorem hprime_932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (115838856653813, 1), (156343563334940841319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP18.primeP115838856653813
  · exact FacP23.primeP156343563334940841319

private theorem hprime_933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (59, 1), (61, 1), (173, 1), (174272963031179, 1), (1420639212082819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP59
  · exact FacP0.primeP61
  · exact FacP0.primeP173
  · exact FacP18.primeP174272963031179
  · exact FacP19.primeP1420639212082819

private theorem hprime_934 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2927, 1), (11062897, 1), (3617414538495662930436713, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2927
  · exact FacP8.primeP11062897
  · exact FacP25.primeP3617414538495662930436713

private theorem hprime_935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (18174929, 1), (36865100697717574251927532213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP18174929
  · exact FacP28.primeP36865100697717574251927532213

private theorem hprime_936 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (31, 1), (719, 1), (3637, 1), (180337, 1), (65307330366577005191, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP719
  · exact FacP0.primeP3637
  · exact FacP4.primeP180337
  · exact FacP22.primeP65307330366577005191

private theorem hprime_937 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (71, 1), (1887174010066224526428847383630329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP30.primeP1887174010066224526428847383630329

private theorem hprime_938 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (59, 1), (454117802689612475581079801083271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP30.primeP454117802689612475581079801083271

private theorem hprime_939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (30828312310073, 1), (234923444277796839750847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP30828312310073
  · exact FacP25.primeP234923444277796839750847

private theorem hprime_940 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (17, 1), (23, 1), (3919777, 1), (48377051, 1), (70103981, 1), (74822549, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP7.primeP3919777
  · exact FacP9.primeP48377051
  · exact FacP9.primeP70103981
  · exact FacP9.primeP74822549

private theorem hprime_941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (55469, 1), (12072537047608045354653409476943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP2.primeP55469
  · exact FacP29.primeP12072537047608045354653409476943

private theorem hprime_942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (52321, 1), (5669537, 1), (443849951155571419021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP2.primeP52321
  · exact FacP7.primeP5669537
  · exact FacP23.primeP443849951155571419021

private theorem hprime_943 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (199, 1), (1306373, 1), (17414904553, 1), (29579419548344207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP199
  · exact FacP6.primeP1306373
  · exact FacP13.primeP17414904553
  · exact FacP20.primeP29579419548344207

private theorem hprime_944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (701, 1), (2454437, 1), (389134025466747570486700381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP701
  · exact FacP6.primeP2454437
  · exact FacP27.primeP389134025466747570486700381

private theorem hprime_945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (191, 1), (230501, 1), (212258573350361, 1), (774880267974979, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP191
  · exact FacP4.primeP230501
  · exact FacP18.primeP212258573350361
  · exact FacP18.primeP774880267974979

private theorem hprime_946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (11317, 1), (5056148621, 1), (11700435101694853519519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP11317
  · exact FacP12.primeP5056148621
  · exact FacP24.primeP11700435101694853519519

private theorem hprime_947 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (69705083757954767003328837186283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP29.primeP69705083757954767003328837186283

private theorem hprime_948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131441, 1), (194038730297, 1), (22961829037357754911, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP131441
  · exact FacP14.primeP194038730297
  · exact FacP22.primeP22961829037357754911

private theorem hprime_949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (31, 1), (1237, 1), (992269, 1), (1408382201185354912470227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP1237
  · exact FacP5.primeP992269
  · exact FacP25.primeP1408382201185354912470227

private theorem hprime_950 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (43, 1), (53, 1), (252877, 1), (2866691, 1), (75027077, 1), (1080186334363, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP4.primeP252877
  · exact FacP6.primeP2866691
  · exact FacP9.primeP75027077
  · exact FacP15.primeP1080186334363

private theorem hprime_951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2341697, 1), (395998243, 1), (7807919703639417277991, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP2341697
  · exact FacP10.primeP395998243
  · exact FacP24.primeP7807919703639417277991

private theorem hprime_952 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (18121, 1), (2172832970757808574960072238067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP1.primeP18121
  · exact FacP28.primeP2172832970757808574960072238067

private theorem hprime_953 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (29, 1), (104623, 1), (417023, 1), (99977291, 1), (7295629356551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP3.primeP104623
  · exact FacP5.primeP417023
  · exact FacP9.primeP99977291
  · exact FacP16.primeP7295629356551

private theorem hprime_954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 2), (71, 1), (69645864285773, 1), (452673096279388921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP17.primeP69645864285773
  · exact FacP21.primeP452673096279388921

private theorem hprime_955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3361, 1), (36691, 1), (3566007877643, 1), (1930020681181987, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3361
  · exact FacP2.primeP36691
  · exact FacP16.primeP3566007877643
  · exact FacP19.primeP1930020681181987

private theorem hprime_956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (9901, 1), (317431, 1), (44848876321, 1), (220529154285511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP1.primeP9901
  · exact FacP4.primeP317431
  · exact FacP14.primeP44848876321
  · exact FacP18.primeP220529154285511

private theorem hprime_957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (3931, 1), (9044460108659, 1), (25482492865468013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP3931
  · exact FacP16.primeP9044460108659
  · exact FacP20.primeP25482492865468013

private theorem hprime_958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (84143, 1), (123081745921217, 1), (327134590537764197, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP3.primeP84143
  · exact FacP18.primeP123081745921217
  · exact FacP21.primeP327134590537764197

private theorem hprime_959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (179, 1), (1289, 1), (368180346455737, 1), (2506907145507199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP179
  · exact FacP0.primeP1289
  · exact FacP18.primeP368180346455737
  · exact FacP19.primeP2506907145507199

private theorem hprime_960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7855009, 1), (1080229779353, 1), (136995488705761711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP7855009
  · exact FacP15.primeP1080229779353
  · exact FacP20.primeP136995488705761711

private theorem hprime_961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (47, 1), (227, 1), (3769, 1), (820711, 1), (4173535523, 1), (15461246279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP0.primeP227
  · exact FacP0.primeP3769
  · exact FacP5.primeP820711
  · exact FacP12.primeP4173535523
  · exact FacP13.primeP15461246279

private theorem hprime_962 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (1668539, 1), (80170742036409608068137080147, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1668539
  · exact FacP28.primeP80170742036409608068137080147

private theorem hprime_963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1583, 1), (10177, 1), (41512003154201784168009711493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1583
  · exact FacP1.primeP10177
  · exact FacP28.primeP41512003154201784168009711493

private theorem hprime_964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (2411, 1), (188490779, 1), (1833024112608708594907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP0.primeP2411
  · exact FacP10.primeP188490779
  · exact FacP23.primeP1833024112608708594907

private theorem hprime_965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (3943, 1), (81382233817, 1), (285283658211024052403, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP3943
  · exact FacP14.primeP81382233817
  · exact FacP23.primeP285283658211024052403

private theorem hprime_966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1187, 1), (171823, 1), (35471270860414388272127436251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1187
  · exact FacP4.primeP171823
  · exact FacP28.primeP35471270860414388272127436251

private theorem hprime_967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (20565527, 1), (32508044973700649354509392331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP20565527
  · exact FacP28.primeP32508044973700649354509392331

private theorem hprime_968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (3533, 1), (34403, 1), (763549, 1), (42405842357, 1), (122932201253, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3533
  · exact FacP2.primeP34403
  · exact FacP5.primeP763549
  · exact FacP13.primeP42405842357
  · exact FacP14.primeP122932201253

private theorem hprime_969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (12950784942336797, 1), (1779937168519691833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP19.primeP12950784942336797
  · exact FacP21.primeP1779937168519691833

private theorem hprime_970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7233336040321554707457385246007530849, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7233336040321554707457385246007530849

private theorem hprime_971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (113, 1), (277, 1), (16693, 1), (12634248607157320964351694913, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP113
  · exact FacP0.primeP277
  · exact FacP1.primeP16693
  · exact FacP27.primeP12634248607157320964351694913

private theorem hprime_972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (8461040389614521301724414468459273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP30.primeP8461040389614521301724414468459273

private theorem hprime_973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 2), (67, 1), (5395394161959876185994896200091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP0.primeP67
  · exact FacP29.primeP5395394161959876185994896200091

private theorem hprime_974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1711055760611, 1), (4226728477246725098010977, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP1711055760611
  · exact FacP25.primeP4226728477246725098010977

private theorem hprime_975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (569, 1), (417217, 1), (8939670193, 1), (14348261163683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP569
  · exact FacP5.primeP417217
  · exact FacP13.primeP8939670193
  · exact FacP17.primeP14348261163683

private theorem hprime_976 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (1607, 1), (7561, 1), (23241368714788012455678029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP1607
  · exact FacP0.primeP7561
  · exact FacP26.primeP23241368714788012455678029

private theorem hprime_977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (461, 1), (998897, 1), (2412720237859, 1), (5954005747973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP0.primeP461
  · exact FacP5.primeP998897
  · exact FacP16.primeP2412720237859
  · exact FacP16.primeP5954005747973

private theorem hprime_978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4523, 1), (147696005301699438831986221954741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP4523
  · exact FacP29.primeP147696005301699438831986221954741

private theorem hprime_979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 2), (47, 1), (516349, 1), (33593393, 1), (6477483854969982359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP5.primeP516349
  · exact FacP9.primeP33593393
  · exact FacP22.primeP6477483854969982359

private theorem hprime_980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (2503, 1), (87881, 1), (30758033, 1), (702300196299584881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP2503
  · exact FacP3.primeP87881
  · exact FacP9.primeP30758033
  · exact FacP21.primeP702300196299584881

private theorem hprime_981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (667906193573918985094068505437916273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP667906193573918985094068505437916273

private theorem hprime_982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (176308899584078423726180980600753601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP30.primeP176308899584078423726180980600753601

private theorem hprime_983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1120607580003696217157678209061546437, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP1120607580003696217157678209061546437

private theorem hprime_984 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (109, 1), (4679, 1), (15809, 1), (56809, 1), (1478049239469964156511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP0.primeP4679
  · exact FacP1.primeP15809
  · exact FacP2.primeP56809
  · exact FacP23.primeP1478049239469964156511

private theorem hprime_985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1249, 1), (29852023, 1), (17909498117326835002528267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1249
  · exact FacP9.primeP29852023
  · exact FacP26.primeP17909498117326835002528267

private theorem hprime_986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5393, 1), (637653078501917, 1), (2101711297978508119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5393
  · exact FacP18.primeP637653078501917
  · exact FacP21.primeP2101711297978508119

private theorem hprime_987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (325054157177, 1), (6086662879626355081431193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP15.primeP325054157177
  · exact FacP26.primeP6086662879626355081431193

private theorem hprime_988 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2617, 1), (48989, 1), (3922157, 1), (265537881730001887973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2617
  · exact FacP2.primeP48989
  · exact FacP7.primeP3922157
  · exact FacP23.primeP265537881730001887973

private theorem hprime_989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7643, 1), (17388521, 1), (54371071488469403178766001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7643
  · exact FacP8.primeP17388521
  · exact FacP26.primeP54371071488469403178766001

private theorem hprime_990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (14551, 1), (13045441, 1), (55794881809, 1), (63013555459021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP14551
  · exact FacP8.primeP13045441
  · exact FacP14.primeP55794881809
  · exact FacP17.primeP63013555459021

private theorem hprime_991 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (13, 1), (23, 1), (37, 1), (47, 1), (6649063, 1), (177590848100734548476413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP47
  · exact FacP7.primeP6649063
  · exact FacP25.primeP177590848100734548476413

private theorem hprime_992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (148874082794030907761620149673389731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP148874082794030907761620149673389731

private theorem hprime_993 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (467, 1), (1151, 1), (4999, 1), (4266103169, 1), (2681085988719917, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP467
  · exact FacP0.primeP1151
  · exact FacP0.primeP4999
  · exact FacP12.primeP4266103169
  · exact FacP19.primeP2681085988719917

private theorem hprime_994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (57327289, 1), (930979978087, 1), (40004020556441, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP57327289
  · exact FacP15.primeP930979978087
  · exact FacP17.primeP40004020556441

private theorem hprime_995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (167, 1), (449, 1), (3337991, 1), (8878201, 1), (37133209378840607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP167
  · exact FacP0.primeP449
  · exact FacP7.primeP3337991
  · exact FacP8.primeP8878201
  · exact FacP20.primeP37133209378840607

private theorem hprime_996 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (2341, 1), (18987429473, 1), (3001142663291594826611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2341
  · exact FacP13.primeP18987429473
  · exact FacP24.primeP3001142663291594826611

private theorem hprime_997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (179, 1), (1291, 1), (67987, 1), (271451104637095136425279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP179
  · exact FacP0.primeP1291
  · exact FacP3.primeP67987
  · exact FacP25.primeP271451104637095136425279

private theorem hprime_998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (438793, 1), (1426367597, 1), (1855755684276144545023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP438793
  · exact FacP11.primeP1426367597
  · exact FacP23.primeP1855755684276144545023

private theorem hprime_999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (13003, 1), (197273, 1), (367771, 1), (34638264997837505401, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP1.primeP13003
  · exact FacP4.primeP197273
  · exact FacP4.primeP367771
  · exact FacP22.primeP34638264997837505401

private theorem hprime_1000 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (29, 1), (5614914490117, 1), (120468767312693691379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP16.primeP5614914490117
  · exact FacP23.primeP120468767312693691379

private theorem hprime_1001 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (321169, 1), (115163479, 1), (3326806603, 1), (54236174497, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP4.primeP321169
  · exact FacP10.primeP115163479
  · exact FacP12.primeP3326806603
  · exact FacP14.primeP54236174497

private theorem hprime_1002 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4567, 1), (686011, 1), (2106718575291998472689234711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4567
  · exact FacP5.primeP686011
  · exact FacP27.primeP2106718575291998472689234711

private theorem hprime_1003 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (10333, 1), (23105959, 1), (2091267859, 1), (1335181558098823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP10333
  · exact FacP8.primeP23105959
  · exact FacP12.primeP2091267859
  · exact FacP19.primeP1335181558098823

private theorem hprime_1004 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (10133, 1), (455681, 1), (329082888097, 1), (23088439615603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP1.primeP10133
  · exact FacP5.primeP455681
  · exact FacP15.primeP329082888097
  · exact FacP17.primeP23088439615603

private theorem hprime_1005 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (133301326814770854627926807300522567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP133301326814770854627926807300522567

private theorem hprime_1006 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (28163, 1), (343591, 1), (18393866153608291826082263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP1.primeP28163
  · exact FacP4.primeP343591
  · exact FacP26.primeP18393866153608291826082263

private theorem hprime_1007 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (227, 1), (101212663, 1), (36905500468918074053907619, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP227
  · exact FacP9.primeP101212663
  · exact FacP26.primeP36905500468918074053907619

private theorem hprime_1008 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (39201941982895688674336534030306649, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP39201941982895688674336534030306649

private theorem hprime_1009 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (10613, 1), (60589, 1), (1047650251, 1), (72869292724192733, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP10613
  · exact FacP2.primeP60589
  · exact FacP11.primeP1047650251
  · exact FacP20.primeP72869292724192733

private theorem hprime_1010 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (313, 1), (63515065178243883417025959522133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP313
  · exact FacP29.primeP63515065178243883417025959522133

private theorem hprime_1011 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (73, 1), (1848199453, 1), (1311232247459126033413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP73
  · exact FacP12.primeP1848199453
  · exact FacP23.primeP1311232247459126033413

private theorem hprime_1012 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (131, 1), (557, 1), (94224041, 1), (83979720725351871653081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP0.primeP557
  · exact FacP9.primeP94224041
  · exact FacP24.primeP83979720725351871653081

private theorem hprime_1013 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1061, 1), (76445801, 1), (6844166176091855695754459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1061
  · exact FacP9.primeP76445801
  · exact FacP26.primeP6844166176091855695754459

private theorem hprime_1014 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (68635239998248881774927458607227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP29.primeP68635239998248881774927458607227

private theorem hprime_1015 : ∀ q e, (q, e) ∈ [(5, 3), (7, 3), (229, 1), (671591, 1), (6408598577, 1), (2800300321114717, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP229
  · exact FacP5.primeP671591
  · exact FacP12.primeP6408598577
  · exact FacP19.primeP2800300321114717

private theorem hprime_1016 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (258180261485857619346464582457469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP29.primeP258180261485857619346464582457469

private theorem hprime_1017 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (3708904968110542083270538166044157, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP30.primeP3708904968110542083270538166044157

private theorem hprime_1018 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (30937, 1), (131512238364491500868485709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP2.primeP30937
  · exact FacP26.primeP131512238364491500868485709

private theorem hprime_1019 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (2196619, 1), (472433513, 1), (5062273678814174723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP6.primeP2196619
  · exact FacP11.primeP472433513
  · exact FacP22.primeP5062273678814174723

private theorem hprime_1020 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (12401, 1), (466928161669535053783745581639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP12401
  · exact FacP28.primeP466928161669535053783745581639

private theorem hprime_1021 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (19611822740275142929432760268894697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP19611822740275142929432760268894697

private theorem hprime_1022 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (18122881876004219, 1), (9257565123873999199, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP20.primeP18122881876004219
  · exact FacP22.primeP9257565123873999199

private theorem hprime_1023 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (18077, 1), (8028996655714650583453840368661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP1.primeP18077
  · exact FacP29.primeP8028996655714650583453840368661

private theorem hprime_1024 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (827, 1), (28311210705022404604977605499163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP827
  · exact FacP29.primeP28311210705022404604977605499163

private theorem hprime_1025 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (157, 1), (5147, 1), (30971, 1), (187068435742340726576213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP157
  · exact FacP0.primeP5147
  · exact FacP2.primeP30971
  · exact FacP25.primeP187068435742340726576213

private theorem hprime_1026 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (313, 1), (43742223013, 1), (37764364547124563449627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP313
  · exact FacP14.primeP43742223013
  · exact FacP24.primeP37764364547124563449627

private theorem hprime_1027 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (21503, 1), (892468375293961267970484060119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP21503
  · exact FacP28.primeP892468375293961267970484060119

private theorem hprime_1028 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (443, 1), (8521, 1), (10303, 1), (103857329, 1), (164809211349718633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP443
  · exact FacP0.primeP8521
  · exact FacP1.primeP10303
  · exact FacP9.primeP103857329
  · exact FacP20.primeP164809211349718633

private theorem hprime_1029 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (1054903, 1), (2065803164473, 1), (114123738062617463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP6.primeP1054903
  · exact FacP16.primeP2065803164473
  · exact FacP20.primeP114123738062617463

private theorem hprime_1030 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (73, 1), (4167072830957, 1), (6993247610926524263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP73
  · exact FacP16.primeP4167072830957
  · exact FacP22.primeP6993247610926524263

private theorem hprime_1031 : ∀ q e, (q, e) ∈ [(5, 1), (19, 1), (23, 1), (20443, 1), (108272859337, 1), (730429714849941553, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP1.primeP20443
  · exact FacP14.primeP108272859337
  · exact FacP21.primeP730429714849941553

private theorem hprime_1032 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (31, 1), (2179405301, 1), (108633851093, 1), (129867764339, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP12.primeP2179405301
  · exact FacP14.primeP108633851093
  · exact FacP14.primeP129867764339

private theorem hprime_1033 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (26621014541664716329845709427275691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP26621014541664716329845709427275691

private theorem hprime_1034 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (251, 1), (1151, 1), (2408729, 1), (16864514231, 1), (961102642607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP0.primeP251
  · exact FacP0.primeP1151
  · exact FacP6.primeP2408729
  · exact FacP13.primeP16864514231
  · exact FacP15.primeP961102642607

private theorem hprime_1035 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (549845353, 1), (279040218902899799391658721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP11.primeP549845353
  · exact FacP27.primeP279040218902899799391658721

private theorem hprime_1036 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (337, 1), (359, 1), (16334759871639317184318916177037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP337
  · exact FacP0.primeP359
  · exact FacP29.primeP16334759871639317184318916177037

private theorem hprime_1037 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (6709, 1), (270587, 1), (1434956249, 1), (2768078676588134531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP6709
  · exact FacP4.primeP270587
  · exact FacP11.primeP1434956249
  · exact FacP21.primeP2768078676588134531

private theorem hprime_1038 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (787, 1), (15227, 1), (1180365924757, 1), (7263578649683347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP787
  · exact FacP1.primeP15227
  · exact FacP15.primeP1180365924757
  · exact FacP19.primeP7263578649683347

private theorem hprime_1039 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 2), (661, 1), (43763020205230071604706019488801, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP661
  · exact FacP29.primeP43763020205230071604706019488801

private theorem hprime_1040 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (184909837264319, 1), (197928686021424949963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP18.primeP184909837264319
  · exact FacP23.primeP197928686021424949963

private theorem hprime_1041 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (43, 1), (15470491240522743760553713859016929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP30.primeP15470491240522743760553713859016929

private theorem hprime_1042 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (1117, 1), (5061941302348547094382856144029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP1117
  · exact FacP29.primeP5061941302348547094382856144029

private theorem hprime_1043 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 2), (19, 1), (23, 1), (6131, 1), (6521, 1), (7639, 1), (1023391249, 1), (387583587289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP6131
  · exact FacP0.primeP6521
  · exact FacP0.primeP7639
  · exact FacP11.primeP1023391249
  · exact FacP15.primeP387583587289

private theorem hprime_1044 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (79, 1), (8923, 1), (133727159, 1), (240957836281463401231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP79
  · exact FacP0.primeP8923
  · exact FacP10.primeP133727159
  · exact FacP23.primeP240957836281463401231

private theorem hprime_1045 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (47, 1), (743, 1), (12142433485279107442761634850089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP47
  · exact FacP0.primeP743
  · exact FacP29.primeP12142433485279107442761634850089

private theorem hprime_1046 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (8914379269, 1), (14920500447319343772324371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP8914379269
  · exact FacP26.primeP14920500447319343772324371

private theorem hprime_1047 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5119, 1), (119896426631599, 1), (1890877066258733999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5119
  · exact FacP18.primeP119896426631599
  · exact FacP21.primeP1890877066258733999

private theorem hprime_1048 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (19813, 1), (244169155333, 1), (137433116644928346353, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP19813
  · exact FacP14.primeP244169155333
  · exact FacP23.primeP137433116644928346353

private theorem hprime_1049 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (2437, 1), (28871, 1), (14596279, 1), (49796354479489941101, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP2437
  · exact FacP2.primeP28871
  · exact FacP8.primeP14596279
  · exact FacP22.primeP49796354479489941101

private theorem hprime_1050 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (5209, 1), (25524664428060778689216351035419, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5209
  · exact FacP29.primeP25524664428060778689216351035419

private theorem hprime_1051 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (379268889034329433793843366729112551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP30.primeP379268889034329433793843366729112551

private theorem hprime_1052 : ∀ q e, (q, e) ∈ [(5, 1), (13, 1), (23, 1), (149, 1), (1597, 1), (15956049154387, 1), (622141093228723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP149
  · exact FacP0.primeP1597
  · exact FacP17.primeP15956049154387
  · exact FacP18.primeP622141093228723

private theorem hprime_1053 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (21258649, 1), (338881650468573206757037607851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP8.primeP21258649
  · exact FacP28.primeP338881650468573206757037607851

private theorem hprime_1054 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (6884932910636514983582010198133423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP6884932910636514983582010198133423

private theorem hprime_1055 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1689703, 1), (4269049, 1), (92102337426284234868031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1689703
  · exact FacP7.primeP4269049
  · exact FacP24.primeP92102337426284234868031

private theorem hprime_1056 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (113, 1), (383937347293723, 1), (5355659364947353313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP0.primeP113
  · exact FacP18.primeP383937347293723
  · exact FacP22.primeP5355659364947353313

private theorem hprime_1057 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (39079340770429285123639158892497379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP30.primeP39079340770429285123639158892497379

private theorem hprime_1058 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (293, 1), (165330029, 1), (1012290828822748257413843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP293
  · exact FacP10.primeP165330029
  · exact FacP25.primeP1012290828822748257413843

private theorem hprime_1059 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (2224858266196669, 1), (85644393604493527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP19.primeP2224858266196669
  · exact FacP20.primeP85644393604493527

private theorem hprime_1060 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2473, 1), (8287, 1), (48607033, 1), (1746855511, 1), (4139162410451, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2473
  · exact FacP0.primeP8287
  · exact FacP9.primeP48607033
  · exact FacP11.primeP1746855511
  · exact FacP16.primeP4139162410451

private theorem hprime_1061 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (142799, 1), (29444179, 1), (140282977, 1), (45049971302939, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP142799
  · exact FacP9.primeP29444179
  · exact FacP10.primeP140282977
  · exact FacP17.primeP45049971302939

private theorem hprime_1062 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (283, 1), (307, 1), (7643550476841457320614514191689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP283
  · exact FacP0.primeP307
  · exact FacP29.primeP7643550476841457320614514191689

private theorem hprime_1063 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (83, 1), (683, 1), (1124717486239, 1), (52952006155356494029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP83
  · exact FacP0.primeP683
  · exact FacP15.primeP1124717486239
  · exact FacP22.primeP52952006155356494029

private theorem hprime_1064 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (3923, 1), (18757, 1), (2364353, 1), (1118606032513313561083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP3923
  · exact FacP1.primeP18757
  · exact FacP6.primeP2364353
  · exact FacP23.primeP1118606032513313561083

private theorem hprime_1065 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (12109, 1), (146018101741, 1), (93037429855026814769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP12109
  · exact FacP14.primeP146018101741
  · exact FacP23.primeP93037429855026814769

private theorem hprime_1066 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (350940565929281, 1), (9619592224138462192357, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP350940565929281
  · exact FacP24.primeP9619592224138462192357

private theorem hprime_1067 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (239, 1), (359407, 1), (5199167, 1), (5062661977398311227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP239
  · exact FacP4.primeP359407
  · exact FacP7.primeP5199167
  · exact FacP22.primeP5062661977398311227

private theorem hprime_1068 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (17, 1), (23, 1), (1153, 1), (1429, 1), (63803, 1), (4563623409704419661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP1153
  · exact FacP0.primeP1429
  · exact FacP2.primeP63803
  · exact FacP22.primeP4563623409704419661

private theorem hprime_1069 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (107, 1), (563, 1), (576565687, 1), (61215848067151982683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP107
  · exact FacP0.primeP563
  · exact FacP11.primeP576565687
  · exact FacP22.primeP61215848067151982683

private theorem hprime_1070 : ∀ q e, (q, e) ∈ [(7, 1), (13, 1), (17, 2), (23, 1), (167, 1), (1273639, 1), (60237493, 1), (336421946208589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP6.primeP1273639
  · exact FacP9.primeP60237493
  · exact FacP18.primeP336421946208589

private theorem hprime_1071 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4497817, 1), (1600666352641248174079753175923, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4497817
  · exact FacP28.primeP1600666352641248174079753175923

private theorem hprime_1072 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (51066066356448813791053215636334951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP51066066356448813791053215636334951

private theorem hprime_1073 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (919, 1), (35401, 1), (15601697763044288317215461971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP919
  · exact FacP2.primeP35401
  · exact FacP27.primeP15601697763044288317215461971

private theorem hprime_1074 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (727, 1), (1042444414477, 1), (875839135870276596233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP727
  · exact FacP15.primeP1042444414477
  · exact FacP23.primeP875839135870276596233

private theorem hprime_1075 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (203911, 1), (94487938829587, 1), (165047550343604503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP203911
  · exact FacP17.primeP94487938829587
  · exact FacP20.primeP165047550343604503

private theorem hprime_1076 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (167, 1), (7673, 1), (22619, 1), (22896043781020708208052787, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP167
  · exact FacP0.primeP7673
  · exact FacP1.primeP22619
  · exact FacP26.primeP22896043781020708208052787

private theorem hprime_1077 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (547, 1), (13157539367854228807436484899375221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP547
  · exact FacP30.primeP13157539367854228807436484899375221

private theorem hprime_1078 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (47, 1), (2027, 1), (13613, 1), (2767627, 1), (42308525099346811993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP47
  · exact FacP0.primeP2027
  · exact FacP1.primeP13613
  · exact FacP6.primeP2767627
  · exact FacP22.primeP42308525099346811993

private theorem hprime_1079 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (663344630145623110092301607564213989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP663344630145623110092301607564213989

private theorem hprime_1080 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (20809417, 1), (28118390745817364621975711627, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP20809417
  · exact FacP28.primeP28118390745817364621975711627

private theorem hprime_1081 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (19, 1), (23, 1), (59, 1), (118344361793763071738257159812443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP29.primeP118344361793763071738257159812443

private theorem hprime_1082 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (557, 1), (20410849169, 1), (25233510573387874177117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP557
  · exact FacP13.primeP20410849169
  · exact FacP24.primeP25233510573387874177117

private theorem hprime_1083 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2158164779, 1), (1105400407697, 1), (20544059717407, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP12.primeP2158164779
  · exact FacP15.primeP1105400407697
  · exact FacP17.primeP20544059717407

private theorem hprime_1084 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (1136128551445997, 1), (1014725425399958743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP19.primeP1136128551445997
  · exact FacP21.primeP1014725425399958743

private theorem hprime_1085 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (169391239783830096547618850292850193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP169391239783830096547618850292850193

private theorem hprime_1086 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (3352277, 1), (11988853, 1), (26032057, 1), (37282409689241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP7.primeP3352277
  · exact FacP8.primeP11988853
  · exact FacP8.primeP26032057
  · exact FacP17.primeP37282409689241

private theorem hprime_1087 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29933217403, 1), (1284400868391263610860317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP13.primeP29933217403
  · exact FacP25.primeP1284400868391263610860317

private theorem hprime_1088 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (41134813732879, 1), (422654075200120591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP17.primeP41134813732879
  · exact FacP21.primeP422654075200120591

private theorem hprime_1089 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (197, 1), (31025244472949, 1), (113412374441063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP197
  · exact FacP17.primeP31025244472949
  · exact FacP18.primeP113412374441063

private theorem hprime_1090 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (2501709312060054572412042227351837, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP30.primeP2501709312060054572412042227351837

private theorem hprime_1091 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (2371, 1), (52567, 1), (2637150233, 1), (3889209345476621, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP2371
  · exact FacP2.primeP52567
  · exact FacP12.primeP2637150233
  · exact FacP19.primeP3889209345476621

private theorem hprime_1092 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (5857, 1), (31249, 1), (278609519340991623023598013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP5857
  · exact FacP2.primeP31249
  · exact FacP27.primeP278609519340991623023598013

private theorem hprime_1093 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (149, 1), (1290986513, 1), (151358040154027714749043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP149
  · exact FacP11.primeP1290986513
  · exact FacP25.primeP151358040154027714749043

private theorem hprime_1094 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4241, 1), (90469, 1), (163715413201, 1), (746763943577629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP4241
  · exact FacP3.primeP90469
  · exact FacP14.primeP163715413201
  · exact FacP18.primeP746763943577629

private theorem hprime_1095 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (31, 1), (2912227, 1), (15349721, 1), (19327967, 1), (268480902694877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP31
  · exact FacP7.primeP2912227
  · exact FacP8.primeP15349721
  · exact FacP8.primeP19327967
  · exact FacP18.primeP268480902694877

private theorem hprime_1096 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (281, 1), (3181, 1), (6359, 1), (10597, 1), (34513, 1), (1117549, 1), (409845589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP281
  · exact FacP0.primeP3181
  · exact FacP0.primeP6359
  · exact FacP1.primeP10597
  · exact FacP2.primeP34513
  · exact FacP6.primeP1117549
  · exact FacP10.primeP409845589

private theorem hprime_1097 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (2729, 1), (5701, 1), (6493202819047610466544952653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2729
  · exact FacP0.primeP5701
  · exact FacP27.primeP6493202819047610466544952653

private theorem hprime_1098 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (21447719, 1), (424265620963519468855819, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP21447719
  · exact FacP25.primeP424265620963519468855819

private theorem hprime_1099 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (4931, 1), (6301, 1), (47779, 1), (508693, 1), (328307909660766797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP0.primeP4931
  · exact FacP0.primeP6301
  · exact FacP2.primeP47779
  · exact FacP5.primeP508693
  · exact FacP21.primeP328307909660766797

private theorem hprime_1100 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (56599, 1), (20484665680185543723580043482039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP56599
  · exact FacP29.primeP20484665680185543723580043482039

private theorem hprime_1101 : ∀ q e, (q, e) ∈ [(5, 1), (7, 5), (13, 1), (19, 1), (31130454840977, 1), (4887406749576829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP17.primeP31130454840977
  · exact FacP19.primeP4887406749576829

private theorem hprime_1102 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (311, 1), (2490119, 1), (575636909, 1), (9833918304937079, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP6.primeP2490119
  · exact FacP11.primeP575636909
  · exact FacP19.primeP9833918304937079

private theorem hprime_1103 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (71, 2), (430487, 1), (596917603, 1), (145205043567698551, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP71
  · exact FacP5.primeP430487
  · exact FacP11.primeP596917603
  · exact FacP20.primeP145205043567698551

private theorem hprime_1104 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (12163, 1), (3050239, 1), (939692351590485808368181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP1.primeP12163
  · exact FacP7.primeP3050239
  · exact FacP25.primeP939692351590485808368181

private theorem hprime_1105 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (1549, 1), (63884911859, 1), (119301484382628934643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP1549
  · exact FacP14.primeP63884911859
  · exact FacP23.primeP119301484382628934643

private theorem hprime_1106 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (662292299579942129010151272778939067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP662292299579942129010151272778939067

private theorem hprime_1107 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1303, 1), (33055019, 1), (15375731803678665932813387, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1303
  · exact FacP9.primeP33055019
  · exact FacP26.primeP15375731803678665932813387

private theorem hprime_1108 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (47, 1), (2817952818478070525776745213775491, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP30.primeP2817952818478070525776745213775491

private theorem hprime_1109 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4637783, 1), (182561935256462051571245581567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4637783
  · exact FacP28.primeP182561935256462051571245581567

private theorem hprime_1110 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (653286358223141, 1), (11000830294998805188509, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP18.primeP653286358223141
  · exact FacP24.primeP11000830294998805188509

private theorem hprime_1111 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (79, 1), (983, 1), (7443844636038417802329076654211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP79
  · exact FacP0.primeP983
  · exact FacP29.primeP7443844636038417802329076654211

private theorem hprime_1112 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (157, 1), (99523, 1), (19440177103, 1), (2856972228065951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP157
  · exact FacP3.primeP99523
  · exact FacP13.primeP19440177103
  · exact FacP19.primeP2856972228065951

private theorem hprime_1113 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (8824237, 1), (160028120589119, 1), (468813125391371, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP8.primeP8824237
  · exact FacP18.primeP160028120589119
  · exact FacP18.primeP468813125391371

private theorem hprime_1114 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8017, 1), (1209390279659, 1), (741106019855721315689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8017
  · exact FacP15.primeP1209390279659
  · exact FacP23.primeP741106019855721315689

private theorem hprime_1115 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (863, 1), (146183159, 1), (164922773347626432223727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP863
  · exact FacP10.primeP146183159
  · exact FacP25.primeP164922773347626432223727

private theorem hprime_1116 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (14231501, 1), (13933835631257526020630458013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP8.primeP14231501
  · exact FacP27.primeP13933835631257526020630458013

private theorem hprime_1117 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (37, 1), (4767379, 1), (197503158391467308007498461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP7.primeP4767379
  · exact FacP26.primeP197503158391467308007498461

private theorem hprime_1118 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (2957, 1), (238879, 1), (1263741901, 1), (2113248805664138687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP2957
  · exact FacP4.primeP238879
  · exact FacP11.primeP1263741901
  · exact FacP21.primeP2113248805664138687

private theorem hprime_1119 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (45403, 1), (1174059756522506094695573166851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP2.primeP45403
  · exact FacP28.primeP1174059756522506094695573166851

private theorem hprime_1120 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (17758767007, 1), (7452429188851753707206603, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP13.primeP17758767007
  · exact FacP26.primeP7452429188851753707206603

private theorem hprime_1121 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (311, 1), (47017, 1), (4191581, 1), (92347267, 1), (5177878964477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP311
  · exact FacP2.primeP47017
  · exact FacP7.primeP4191581
  · exact FacP9.primeP92347267
  · exact FacP16.primeP5177878964477

private theorem hprime_1122 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (479, 1), (41420873671, 1), (33343682176124149087183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP479
  · exact FacP13.primeP41420873671
  · exact FacP24.primeP33343682176124149087183

private theorem hprime_1123 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (19, 1), (29, 1), (410807, 1), (622201692919, 1), (12918104616049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP29
  · exact FacP5.primeP410807
  · exact FacP15.primeP622201692919
  · exact FacP16.primeP12918104616049

private theorem hprime_1124 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (971, 1), (229242062727347, 1), (27257619788371391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP0.primeP971
  · exact FacP18.primeP229242062727347
  · exact FacP20.primeP27257619788371391

private theorem hprime_1125 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (548546129, 1), (1268026433, 1), (1368279410230321, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP11.primeP548546129
  · exact FacP11.primeP1268026433
  · exact FacP19.primeP1368279410230321

private theorem hprime_1126 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (389, 1), (253522253, 1), (189860040301, 1), (383552555363531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP389
  · exact FacP10.primeP253522253
  · exact FacP14.primeP189860040301
  · exact FacP18.primeP383552555363531

private theorem hprime_1127 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (578857, 1), (25174195246703, 1), (1847596083627193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP578857
  · exact FacP17.primeP25174195246703
  · exact FacP19.primeP1847596083627193

private theorem hprime_1128 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (85933, 1), (452771597124852102151693103957, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP3.primeP85933
  · exact FacP28.primeP452771597124852102151693103957

private theorem hprime_1129 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (41, 1), (43, 1), (129607, 1), (758963, 1), (35404487023, 1), (1169546612251, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP41
  · exact FacP0.primeP43
  · exact FacP3.primeP129607
  · exact FacP5.primeP758963
  · exact FacP13.primeP35404487023
  · exact FacP15.primeP1169546612251

private theorem hprime_1130 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (53, 1), (2495709540937559418819886612313743, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP30.primeP2495709540937559418819886612313743

private theorem hprime_1131 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (986191, 1), (1999515609465667174589752218271, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP986191
  · exact FacP28.primeP1999515609465667174589752218271

private theorem hprime_1132 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (463, 1), (1428271474331894358838285865802211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP463
  · exact FacP30.primeP1428271474331894358838285865802211

private theorem hprime_1133 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (890707, 1), (1549677887, 1), (2441109560252541112201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP5.primeP890707
  · exact FacP11.primeP1549677887
  · exact FacP23.primeP2441109560252541112201

private theorem hprime_1134 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1962403, 1), (72792199673, 1), (4628651614774281823, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP6.primeP1962403
  · exact FacP14.primeP72792199673
  · exact FacP22.primeP4628651614774281823

private theorem hprime_1135 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (137, 1), (181, 1), (120919, 1), (1676497, 1), (1712673929, 1), (32716837187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP137
  · exact FacP0.primeP181
  · exact FacP3.primeP120919
  · exact FacP6.primeP1676497
  · exact FacP11.primeP1712673929
  · exact FacP13.primeP32716837187

private theorem hprime_1136 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (47, 1), (1597, 1), (8807334361160201873469690669413, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP47
  · exact FacP0.primeP1597
  · exact FacP29.primeP8807334361160201873469690669413

private theorem hprime_1137 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (547, 1), (32797, 1), (62347, 1), (487421589419, 1), (1212521457919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP547
  · exact FacP2.primeP32797
  · exact FacP2.primeP62347
  · exact FacP15.primeP487421589419
  · exact FacP15.primeP1212521457919

private theorem hprime_1138 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (19, 1), (23, 1), (131, 1), (9907, 1), (78384330883, 1), (5261255783962261, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP0.primeP131
  · exact FacP1.primeP9907
  · exact FacP14.primeP78384330883
  · exact FacP19.primeP5261255783962261

private theorem hprime_1139 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1307, 1), (4621, 1), (1031299, 1), (3998707, 1), (26535001760543659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1307
  · exact FacP0.primeP4621
  · exact FacP6.primeP1031299
  · exact FacP7.primeP3998707
  · exact FacP20.primeP26535001760543659

private theorem hprime_1140 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (60719, 1), (216698039, 1), (545460098509576061548559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP2.primeP60719
  · exact FacP10.primeP216698039
  · exact FacP25.primeP545460098509576061548559

private theorem hprime_1141 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (1913, 1), (127031, 1), (2406977748867270635980676171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP1913
  · exact FacP3.primeP127031
  · exact FacP27.primeP2406977748867270635980676171

private theorem hprime_1142 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (14731, 1), (447702132069671, 1), (3466688746293301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP1.primeP14731
  · exact FacP18.primeP447702132069671
  · exact FacP19.primeP3466688746293301

private theorem hprime_1143 : ∀ q e, (q, e) ∈ [(7, 1), (17, 1), (23, 1), (169217, 1), (5622664974582755078353527277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP4.primeP169217
  · exact FacP27.primeP5622664974582755078353527277

private theorem hprime_1144 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7175830545043828517940898073497893017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP7175830545043828517940898073497893017

private theorem hprime_1145 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (2711, 1), (38113, 1), (335897, 1), (25407179467323241543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP2711
  · exact FacP2.primeP38113
  · exact FacP4.primeP335897
  · exact FacP22.primeP25407179467323241543

private theorem hprime_1146 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (79, 1), (13309, 1), (1344359, 1), (1239827294316790003691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP79
  · exact FacP1.primeP13309
  · exact FacP6.primeP1344359
  · exact FacP23.primeP1239827294316790003691

private theorem hprime_1147 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (117961013, 1), (60825647668717187383030678673, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP10.primeP117961013
  · exact FacP28.primeP60825647668717187383030678673

private theorem hprime_1148 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (374383915105878057154283216315595643, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP30.primeP374383915105878057154283216315595643

private theorem hprime_1149 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (8731, 1), (34549, 1), (6534390000075920767008449759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP8731
  · exact FacP2.primeP34549
  · exact FacP27.primeP6534390000075920767008449759

private theorem hprime_1150 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (79, 1), (4721, 1), (67601, 1), (329309, 1), (346748512334846669, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP79
  · exact FacP0.primeP4721
  · exact FacP3.primeP67601
  · exact FacP4.primeP329309
  · exact FacP21.primeP346748512334846669

private theorem hprime_1151 : ∀ q e, (q, e) ∈ [(7, 1), (23, 2), (631, 1), (10685790465850731957079390277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP631
  · exact FacP27.primeP10685790465850731957079390277

private theorem hprime_1152 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (5569, 1), (73693, 1), (57447653, 1), (4919103067, 1), (56877137399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP5569
  · exact FacP3.primeP73693
  · exact FacP9.primeP57447653
  · exact FacP12.primeP4919103067
  · exact FacP14.primeP56877137399

private theorem hprime_1153 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (119293, 1), (33581824273, 1), (164852061761155754281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP3.primeP119293
  · exact FacP13.primeP33581824273
  · exact FacP23.primeP164852061761155754281

private theorem hprime_1154 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (347, 1), (313373, 1), (17514442730051, 1), (346706508721393, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP347
  · exact FacP4.primeP313373
  · exact FacP17.primeP17514442730051
  · exact FacP18.primeP346706508721393

private theorem hprime_1155 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (17, 1), (23, 1), (449, 1), (68258413, 1), (1241591203340035950791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP449
  · exact FacP9.primeP68258413
  · exact FacP23.primeP1241591203340035950791

private theorem hprime_1156 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 2), (89, 1), (2643084713, 1), (24407219495414599050523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP89
  · exact FacP12.primeP2643084713
  · exact FacP24.primeP24407219495414599050523

private theorem hprime_1157 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (233, 1), (581981, 1), (31773145133, 1), (457392371158055909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP233
  · exact FacP5.primeP581981
  · exact FacP13.primeP31773145133
  · exact FacP21.primeP457392371158055909

private theorem hprime_1158 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (59, 1), (70183, 1), (11816902352058822130324544183, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP59
  · exact FacP3.primeP70183
  · exact FacP27.primeP11816902352058822130324544183

private theorem hprime_1159 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7321, 1), (22123, 1), (138739553, 1), (319153242660055360457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7321
  · exact FacP1.primeP22123
  · exact FacP10.primeP138739553
  · exact FacP23.primeP319153242660055360457

private theorem hprime_1160 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (50772585175552641464105140133988223, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP30.primeP50772585175552641464105140133988223

private theorem hprime_1161 : ∀ q e, (q, e) ∈ [(5, 4), (7, 1), (23, 1), (5333, 1), (6359233, 1), (4684743821, 1), (33234134928457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP5333
  · exact FacP7.primeP6359233
  · exact FacP12.primeP4684743821
  · exact FacP17.primeP33234134928457

private theorem hprime_1162 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (1149971, 1), (585454372702053090755306352563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP6.primeP1149971
  · exact FacP28.primeP585454372702053090755306352563

private theorem hprime_1163 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (863, 1), (35528267862813747842396401712221, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP863
  · exact FacP29.primeP35528267862813747842396401712221

private theorem hprime_1164 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1158139283778188399802999133556307809, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP31.primeP1158139283778188399802999133556307809

private theorem hprime_1165 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (89, 1), (4097871016311587, 1), (90964238719734871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP89
  · exact FacP19.primeP4097871016311587
  · exact FacP20.primeP90964238719734871

private theorem hprime_1166 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (641, 1), (3593, 1), (714809, 1), (400780577939389609201927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP641
  · exact FacP0.primeP3593
  · exact FacP5.primeP714809
  · exact FacP25.primeP400780577939389609201927

private theorem hprime_1167 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (10663, 1), (61866016621510817472451273351303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP10663
  · exact FacP29.primeP61866016621510817472451273351303

private theorem hprime_1168 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 1), (116060113807010615926412118132319589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP30.primeP116060113807010615926412118132319589

private theorem hprime_1169 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (4309546548707, 1), (153022507901405360074049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP16.primeP4309546548707
  · exact FacP25.primeP153022507901405360074049

private theorem hprime_1170 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (149, 1), (223, 1), (48989, 1), (5711401, 1), (770861542315418136767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP149
  · exact FacP0.primeP223
  · exact FacP2.primeP48989
  · exact FacP7.primeP5711401
  · exact FacP23.primeP770861542315418136767

private theorem hprime_1171 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (43, 1), (37307, 1), (19109628436383845823964909049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP0.primeP43
  · exact FacP2.primeP37307
  · exact FacP27.primeP19109628436383845823964909049

private theorem hprime_1172 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (26233955646325267, 1), (25653330726786123113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP26233955646325267
  · exact FacP22.primeP25653330726786123113

private theorem hprime_1173 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (420401701, 1), (2374321391297689896189623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP420401701
  · exact FacP25.primeP2374321391297689896189623

private theorem hprime_1174 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (37, 1), (89, 1), (1471, 1), (9462191, 1), (14382354959724834906611, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP37
  · exact FacP0.primeP89
  · exact FacP0.primeP1471
  · exact FacP8.primeP9462191
  · exact FacP24.primeP14382354959724834906611

private theorem hprime_1175 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (25127, 1), (28665897355603, 1), (1223864781888319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP1.primeP25127
  · exact FacP17.primeP28665897355603
  · exact FacP19.primeP1223864781888319

private theorem hprime_1176 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (23, 1), (3067, 1), (42984331604072670502298212787981, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP3067
  · exact FacP29.primeP42984331604072670502298212787981

private theorem hprime_1177 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (43, 1), (69600110213, 1), (2393808692878107581256283, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP43
  · exact FacP14.primeP69600110213
  · exact FacP25.primeP2393808692878107581256283

private theorem hprime_1178 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (59, 1), (167700229, 1), (7062339155303, 1), (9430770079769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP59
  · exact FacP10.primeP167700229
  · exact FacP16.primeP7062339155303
  · exact FacP16.primeP9430770079769

private theorem hprime_1179 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31, 1), (1186150814520527140732100676912599, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP30.primeP1186150814520527140732100676912599

private theorem hprime_1180 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (59, 1), (179, 1), (16599589, 1), (2403250691455900802073839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP59
  · exact FacP0.primeP179
  · exact FacP8.primeP16599589
  · exact FacP25.primeP2403250691455900802073839

private theorem hprime_1181 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (67, 1), (60579037, 1), (162331878500307234837036133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP67
  · exact FacP9.primeP60579037
  · exact FacP26.primeP162331878500307234837036133

private theorem hprime_1182 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (27485331770357, 1), (42119278662262822091311, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP17.primeP27485331770357
  · exact FacP24.primeP42119278662262822091311

private theorem hprime_1183 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (71, 1), (229, 1), (311, 1), (7039, 1), (1120623199, 1), (16518100524793937, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP71
  · exact FacP0.primeP229
  · exact FacP0.primeP311
  · exact FacP0.primeP7039
  · exact FacP11.primeP1120623199
  · exact FacP20.primeP16518100524793937

private theorem hprime_1184 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (190283, 1), (10348953597687144806980773630517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP4.primeP190283
  · exact FacP29.primeP10348953597687144806980773630517

private theorem hprime_1185 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (23, 1), (330150407, 1), (79818008168814971410140791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP10.primeP330150407
  · exact FacP26.primeP79818008168814971410140791

private theorem hprime_1186 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (233, 1), (1571, 1), (1799518381044564609592002354803, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP233
  · exact FacP0.primeP1571
  · exact FacP28.primeP1799518381044564609592002354803

private theorem hprime_1187 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (104083651214857001, 1), (68797694859874689691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP20.primeP104083651214857001
  · exact FacP22.primeP68797694859874689691

private theorem hprime_1188 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (1997, 1), (9574369613992846771533065371741, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP1997
  · exact FacP29.primeP9574369613992846771533065371741

private theorem hprime_1189 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (29, 2), (80687, 1), (1611079, 1), (442736948824866072697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP29
  · exact FacP3.primeP80687
  · exact FacP6.primeP1611079
  · exact FacP23.primeP442736948824866072697

private theorem hprime_1190 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (3049, 1), (65581, 1), (1301857, 1), (44796613, 1), (70326116631721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP3049
  · exact FacP2.primeP65581
  · exact FacP6.primeP1301857
  · exact FacP9.primeP44796613
  · exact FacP17.primeP70326116631721

private theorem hprime_1191 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (4253209, 1), (1683420815616248441254196570647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP7.primeP4253209
  · exact FacP28.primeP1683420815616248441254196570647

private theorem hprime_1192 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (683, 1), (378766942009668368611389076379659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP683
  · exact FacP29.primeP378766942009668368611389076379659

private theorem hprime_1193 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (197, 1), (78341, 1), (48383287, 1), (1550142293146904357767, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP197
  · exact FacP3.primeP78341
  · exact FacP9.primeP48383287
  · exact FacP23.primeP1550142293146904357767

private theorem hprime_1194 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (47, 1), (271, 1), (291938791, 1), (61477875258056021246381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP47
  · exact FacP0.primeP271
  · exact FacP10.primeP291938791
  · exact FacP24.primeP61477875258056021246381

private theorem hprime_1195 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (658481554965283342382685507314090483, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP30.primeP658481554965283342382685507314090483

private theorem hprime_1196 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (721970089, 1), (788315087507, 1), (38014149674027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP11.primeP721970089
  · exact FacP15.primeP788315087507
  · exact FacP17.primeP38014149674027

private theorem hprime_1197 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (101, 1), (22397, 1), (291039507838494286021065861229, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP101
  · exact FacP1.primeP22397
  · exact FacP28.primeP291039507838494286021065861229

private theorem hprime_1198 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (456903731, 1), (7359400356775629154127553107, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP11.primeP456903731
  · exact FacP27.primeP7359400356775629154127553107

private theorem hprime_1199 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (17, 1), (23, 1), (191507, 1), (509413, 1), (34586468237, 1), (56346250063, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP4.primeP191507
  · exact FacP5.primeP509413
  · exact FacP13.primeP34586468237
  · exact FacP14.primeP56346250063

def facTablePart_02 : List BandCFacEntry := [
  { C := 125067215, D := 65691648, P := 43628144731, Q := 41530809600, lo := 1332900, hi := 2665797, k := 4093673347435, N0 := 29772875019255141991038121670049916565, pe := [(5, 1), (7, 1), (17, 1), (179, 1), (797, 1), (6512533, 1), (53857044776663641432013, 1)], hprime := hprime_800, heq := rfl },
  { C := 125067215, D := 65691648, P := 51070444723, Q := 48615336000, lo := 1333590, hi := 2667178, k := 4789510399555, N0 := 40796843569036570140731179623243520445, pe := [(5, 1), (7, 2), (37, 1), (117851, 1), (38187874164791797423161987503, 1)], hprime := hprime_801, heq := rfl },
  { C := 125067215, D := 65691648, P := 127700590181, Q := 121561641600, lo := 1333957, hi := 2667910, k := 11972784697685, N0 := 255078052497604314719056730135842246315, pe := [(5, 1), (7, 1), (17, 1), (193, 1), (2221257042692596462046037620375689, 1)], hprime := hprime_802, heq := rfl },
  { C := 125067215, D := 65691648, P := 186502302937, Q := 177536580480, lo := 1334050, hi := 2668097, k := 17484614751625, N0 := 544071129784825842211162692607564294775, pe := [(5, 2), (7, 1), (23, 1), (233, 1), (3122381, 1), (11750059, 1), (15812769225765729433, 1)], hprime := hprime_803, heq := rfl },
  { C := 125067215, D := 65691648, P := 186492074011, Q := 177526843200, lo := 1334943, hi := 2669883, k := 17471961537835, N0 := 544011450777585001101898724710614590165, pe := [(5, 1), (7, 1), (23, 1), (1019, 1), (663190011858642319046073333021187, 1)], hprime := hprime_804, heq := rfl },
  { C := 125067215, D := 65691648, P := 186485254727, Q := 177520351680, lo := 1335539, hi := 2671075, k := 17463526061975, N0 := 543971666591238982690197105922810808425, pe := [(5, 2), (7, 1), (23, 1), (11087, 1), (496419412690867, 1), (24555432671264773, 1)], hprime := hprime_805, heq := rfl },
  { C := 125067215, D := 65691648, P := 186471616159, Q := 177507368640, lo := 1336733, hi := 2673462, k := 17446655110255, N0 := 543892102582901847453532331891593696145, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (29, 1), (59, 1), (331, 1), (313883, 1), (223574440680758138581739, 1)], hprime := hprime_806, heq := rfl },
  { C := 125067215, D := 65691648, P := 127683471451, Q := 121545345600, lo := 1337162, hi := 2674322, k := 11942478518635, N0 := 255009668336062499525563714664283465365, pe := [(5, 1), (7, 1), (5443, 1), (227231, 1), (24652541, 1), (36201167, 1), (6600828167489, 1)], hprime := hprime_807, heq := rfl },
  { C := 125067215, D := 65691648, P := 15052315363, Q := 14328705600, lo := 1337621, hi := 2675238, k := 1407389533555, N0 := 3544001526097073341572437884727458445, pe := [(5, 1), (19, 1), (23, 1), (1657, 1), (3801067, 1), (104946722753, 1), (2453836061671, 1)], hprime := hprime_808, heq := rfl },
  { C := 125067215, D := 65691648, P := 186451158307, Q := 177487894080, lo := 1338527, hi := 2677052, k := 17421348682675, N0 := 543772767481283398565381329705744155725, pe := [(5, 2), (7, 1), (23, 1), (197597, 1), (139648898975461, 1), (4895913167550917, 1)], hprime := hprime_809, heq := rfl },
  { C := 125067215, D := 65691648, P := 1266135391, Q := 1205268480, lo := 1338542, hi := 2677081, k := 118302004015, N0 := 25075383240723983457040657157631185, pe := [(5, 1), (13, 1), (66069919, 1), (150669465923, 1), (38752988499077, 1)], hprime := hprime_810, heq := rfl },
  { C := 125067215, D := 65691648, P := 186444339023, Q := 177481402560, lo := 1339127, hi := 2678251, k := 17412913206815, N0 := 543732992023647183327156638006721276385, pe := [(5, 1), (7, 1), (23, 1), (14101877, 1), (122824233523997, 1), (389967864373453, 1)], hprime := hprime_811, heq := rfl },
  { C := 125067215, D := 65691648, P := 186434110097, Q := 177471665280, lo := 1340027, hi := 2680051, k := 17400259993025, N0 := 543673331564914673961531140173430989375, pe := [(5, 4), (7, 1), (13, 1), (23, 1), (251, 1), (1655827393729170234186902317681, 1)], hprime := hprime_812, heq := rfl },
  { C := 125067215, D := 65691648, P := 10504334767, Q := 9999360000, lo := 1340623, hi := 2681243, k := 979954196095, N0 := 1725934818336990353237135448282603905, pe := [(5, 1), (7, 1), (49312423381056867235346727093788683, 1)], hprime := hprime_813, heq := rfl },
  { C := 125067215, D := 65691648, P := 127659505229, Q := 121522531200, lo := 1341678, hi := 2683353, k := 11900049867965, N0 := 254913945911845384590050187167114804035, pe := [(5, 1), (7, 1), (127, 1), (7547, 1), (2096530961353, 1), (3624484108520669893, 1)], hprime := hprime_814, heq := rfl },
  { C := 125067215, D := 65691648, P := 8322715747, Q := 7922617920, lo := 1342120, hi := 2684236, k := 775564329715, N0 := 1083471285073766047989420306820463885, pe := [(5, 1), (7, 1), (29, 1), (719, 1), (1227299, 1), (1209684435608741037970439, 1)], hprime := hprime_815, heq := rfl },
  { C := 125067215, D := 65691648, P := 31430388481, Q := 29919415680, lo := 13427733, hi := 26855464, k := 292745730865, N0 := 15452063648936357792181472335774000335, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (1321, 1), (129461, 1), (2388091567749379350707921, 1)], hprime := hprime_816, heq := rfl },
  { C := 125067215, D := 65691648, P := 173675229733, Q := 165326031360, lo := 13428925, hi := 26857846, k := 1617484658965, N0 := 471805234084077459388536582093559744235, pe := [(5, 1), (7, 1), (23, 1), (701, 1), (6299, 1), (7907, 1), (1966009, 1), (8538469028132291971, 1)], hprime := hprime_817, heq := rfl },
  { C := 125067215, D := 65691648, P := 10503770033, Q := 9998822400, lo := 1343226, hi := 2686449, k := 978002862305, N0 := 1725749241430962197349762654854225695, pe := [(5, 1), (7, 1), (97784012657, 1), (504245222137670789399461, 1)], hprime := hprime_818, heq := rfl },
  { C := 125067215, D := 65691648, P := 127649233991, Q := 121512753600, lo := 1343623, hi := 2687244, k := 11881866160535, N0 := 254872927516445701880321780440833103465, pe := [(5, 1), (7, 1), (23, 1), (277, 1), (36899, 1), (30976579577070327431248828331, 1)], hprime := hprime_819, heq := rfl },
  { C := 125067215, D := 65691648, P := 186389784751, Q := 177429470400, lo := 1343944, hi := 2687884, k := 17345429399935, N0 := 543414840734816280462220666947223656065, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (563, 1), (92419, 1), (997981756631447509233050953, 1)], hprime := hprime_820, heq := rfl },
  { C := 125067215, D := 65691648, P := 186372736541, Q := 177413241600, lo := 1345456, hi := 2690910, k := 17324340710285, N0 := 543315437551109317758908953997838873715, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (47, 1), (59, 1), (8392827503889227676495721857239, 1)], hprime := hprime_821, heq := rfl },
  { C := 125067215, D := 65691648, P := 12936697877, Q := 12314792112, lo := 1345544, hi := 2691086, k := 1202456558597, N0 := 2617786070555944686256324564826784763, pe := [(7, 1), (17, 1), (23, 1), (79861, 1), (3512819, 1), (501237089, 1), (6801827894149, 1)], hprime := hprime_822, heq := rfl },
  { C := 125067215, D := 65691648, P := 127638962753, Q := 121502976000, lo := 1345574, hi := 2691146, k := 11863682453105, N0 := 254831912421462039099602665320911466895, pe := [(5, 1), (7, 1), (937, 1), (77929, 1), (3815459, 1), (7796231, 1), (23924983, 1), (140108327, 1)], hprime := hprime_823, heq := rfl },
  { C := 125067215, D := 65691648, P := 87243865601, Q := 83049792000, lo := 1345665, hi := 2691328, k := 8108523060785, N0 := 119057588300870095568928570628751819215, pe := [(5, 1), (7, 2), (241, 1), (701, 1), (3359, 1), (967459, 1), (885142845065964761867, 1)], hprime := hprime_824, heq := rfl },
  { C := 125067215, D := 65691648, P := 186359097973, Q := 177400258560, lo := 1346669, hi := 2693336, k := 17307469758565, N0 := 543235921550676099976367278954916724635, pe := [(5, 1), (7, 1), (23, 1), (659, 1), (4217, 1), (58732903, 1), (1130019211, 1), (3658779944993, 1)], hprime := hprime_825, heq := rfl },
  { C := 125067215, D := 65691648, P := 186342049763, Q := 177384029760, lo := 1348189, hi := 2696375, k := 17286381068915, N0 := 543136534733300018223324804296996134285, pe := [(5, 1), (7, 1), (23, 1), (8667133751, 1), (5996535943921, 1), (12981868238447, 1)], hprime := hprime_826, heq := rfl },
  { C := 125067215, D := 65691648, P := 87236975797, Q := 83043233280, lo := 1348495, hi := 2696987, k := 8090870095525, N0 := 119038784476675539897089485901759766875, pe := [(5, 4), (7, 1), (23, 1), (313, 1), (116639, 1), (32403689728809977404169501, 1)], hprime := hprime_827, heq := rfl },
  { C := 125067215, D := 65691648, P := 84384596941, Q := 80327923200, lo := 13486485, hi := 26972968, k := 782542477885, N0 := 111381574042536339341665471820421490115, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (461, 1), (7698151, 1), (53101589, 1), (25317720717426373, 1)], hprime := hprime_828, heq := rfl },
  { C := 125067215, D := 65691648, P := 127621844023, Q := 121486680000, lo := 1348840, hi := 2697676, k := 11833376274055, N0 := 254763561264080423196202565912953325945, pe := [(5, 1), (7, 1), (413173750270424119, 1), (17617186204339768933, 1)], hprime := hprime_829, heq := rfl },
  { C := 125067215, D := 65691648, P := 186331820837, Q := 177374292480, lo := 1349102, hi := 2698202, k := 17273727855125, N0 := 543076907007229270758237783046634231275, pe := [(5, 2), (7, 1), (23, 1), (8167, 1), (41659, 1), (73771, 1), (5375741591545482594557, 1)], hprime := hprime_830, heq := rfl },
  { C := 125067215, D := 65691648, P := 173668410449, Q := 165319539840, lo := 13498796, hi := 26997589, k := 1609049183105, N0 := 471768184166077285068482373866373639295, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (853, 1), (611101, 1), (86482331761280494043017471, 1)], hprime := hprime_831, heq := rfl },
  { C := 125067215, D := 65691648, P := 9390684731, Q := 8939246400, lo := 1350679, hi := 2701355, k := 869538940235, N0 := 1379373253247114992507669099176835765, pe := [(5, 1), (7, 1), (41, 1), (4545899, 1), (211451181944102187466288781, 1)], hprime := hprime_832, heq := rfl },
  { C := 125067215, D := 65691648, P := 186301134059, Q := 177345080640, lo := 1351851, hi := 2703699, k := 17235768213755, N0 := 542898043468614085503299805245305552645, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (42937, 1), (6719177, 1), (179817214196405107044197, 1)], hprime := hprime_833, heq := rfl },
  { C := 125067215, D := 65691648, P := 66654028369, Q := 63449769600, lo := 1352442, hi := 2704880, k := 6163846779265, N0 := 69492843628293804614218375955949956735, pe := [(5, 1), (7, 1), (29, 1), (113, 1), (32198269, 1), (43633577069, 1), (431263055314193, 1)], hprime := hprime_834, heq := rfl },
  { C := 125067215, D := 65691648, P := 186280676207, Q := 177325606080, lo := 1353690, hi := 2707377, k := 17210461786175, N0 := 542778817475868176283610391669217292225, pe := [(5, 2), (7, 1), (23, 1), (79, 1), (2094605028100591, 1), (814944011582594441, 1)], hprime := hprime_835, heq := rfl },
  { C := 125067215, D := 65691648, P := 270656047, Q := 257644800, lo := 1354006, hi := 2708009, k := 25000061695, N0 := 1145836752331430721739499931522305, pe := [(5, 1), (7, 1), (71, 1), (1873, 1), (6485863, 1), (153850393, 1), (246713092259, 1)], hprime := hprime_836, heq := rfl },
  { C := 125067215, D := 65691648, P := 31801859633, Q := 30273048960, lo := 1354593, hi := 2709183, k := 2936213940065, N0 := 15819483923541541444021424282673535135, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (3440869031, 1), (121515150939620268017851, 1)], hprime := hprime_837, heq := rfl },
  { C := 125067215, D := 65691648, P := 51052973393, Q := 48598704000, lo := 1354743, hi := 2709482, k := 4713116773505, N0 := 40768934456904212841403084365073306495, pe := [(5, 1), (7, 1), (1164826698768691795468659553287808757, 1)], hprime := hprime_838, heq := rfl },
  { C := 125067215, D := 65691648, P := 66650562311, Q := 63446470080, lo := 1354919, hi := 2709836, k := 6152255049815, N0 := 69485616365332863514132670677335273385, pe := [(5, 1), (7, 1), (41, 1), (2591, 1), (7193, 1), (47449001, 1), (54756851290385367317, 1)], hprime := hprime_839, heq := rfl },
  { C := 125067215, D := 65691648, P := 64990320529, Q := 61866000000, lo := 13551073, hi := 27102144, k := 599816643265, N0 := 66066963696774901433821800913143356735, pe := [(5, 1), (7, 2), (263, 1), (14503, 1), (34157, 1), (443189, 1), (4670205337022976899, 1)], hprime := hprime_840, heq := rfl },
  { C := 125067215, D := 65691648, P := 127587606563, Q := 121454088000, lo := 1355420, hi := 2710838, k := 11772763915955, N0 := 254626886452784024131146463816704244045, pe := [(5, 1), (7, 1), (367823, 1), (2120207, 1), (55512299, 1), (168046648467640333, 1)], hprime := hprime_841, heq := rfl },
  { C := 125067215, D := 65691648, P := 186256808713, Q := 177302885760, lo := 1355843, hi := 2711682, k := 17180937620665, N0 := 542639737032510284043689416769594782535, pe := [(5, 1), (7, 1), (13, 2), (23, 1), (658199, 1), (6059988366983327871716729077, 1)], hprime := hprime_842, heq := rfl },
  { C := 125067215, D := 65691648, P := 10500946363, Q := 9996134400, lo := 1356396, hi := 2712790, k := 968246193355, N0 := 1724821506561628171892834471361614645, pe := [(5, 1), (7, 2), (9603096515399, 1), (733106011232428743479, 1)], hprime := hprime_843, heq := rfl },
  { C := 125067215, D := 65691648, P := 127580759071, Q := 121447569600, lo := 1356745, hi := 2713486, k := 11760641444335, N0 := 254599555891079437556814298872601179665, pe := [(5, 1), (7, 1), (2317892336961633821, 1), (3138313591818832439, 1)], hprime := hprime_844, heq := rfl },
  { C := 125067215, D := 65691648, P := 15048488341, Q := 14325062400, lo := 1357185, hi := 2714367, k := 1386748830085, N0 := 3542199605979921775885637481653345915, pe := [(5, 1), (23, 2), (1523, 1), (33053, 1), (50627, 1), (525477801074920711379, 1)], hprime := hprime_845, heq := rfl },
  { C := 125067215, D := 65691648, P := 28168559927, Q := 26814412800, lo := 1358468, hi := 2716933, k := 2593338095495, N0 := 12411279835661405489044856725359888505, pe := [(5, 1), (7, 2), (17, 1), (21817, 1), (95415911, 1), (1431481465290774671531, 1)], hprime := hprime_846, heq := rfl },
  { C := 125067215, D := 65691648, P := 127570487833, Q := 121437792000, lo := 1358736, hi := 2717470, k := 11742457736905, N0 := 254558562798869240969490461128413303095, pe := [(5, 1), (7, 1), (23, 1), (1239460249, 1), (255128647648507582960028771, 1)], hprime := hprime_847, heq := rfl },
  { C := 125067215, D := 65691648, P := 186215893009, Q := 177263936640, lo := 1359550, hi := 2719097, k := 17130324765505, N0 := 542401354876696890992126006327665480895, pe := [(5, 1), (7, 1), (23, 1), (673790502952418498126864604133745939, 1)], hprime := hprime_848, heq := rfl },
  { C := 125067215, D := 65691648, P := 173658181523, Q := 165309802560, lo := 13604988, hi := 27209972, k := 1596395969315, N0 := 471712612016798837080112601240838513885, pe := [(5, 1), (7, 1), (23, 1), (4639, 1), (330015614953, 1), (382756650782753369071, 1)], hprime := hprime_849, heq := rfl },
  { C := 125067215, D := 65691648, P := 34049293247, Q := 32412441600, lo := 1360661, hi := 2721320, k := 3129694916495, N0 := 18134412107392482102328823689553211505, pe := [(5, 1), (7, 1), (44085677, 1), (201847421333, 1), (58225699762398923, 1)], hprime := hprime_850, heq := rfl },
  { C := 125067215, D := 65691648, P := 12933799763, Q := 12312033216, lo := 1360864, hi := 2721726, k := 1188653489891, N0 := 2616613293028421395332027431158227229, pe := [(7, 1), (17, 1), (23, 1), (12784231, 1), (74780805115841999463826507, 1)], hprime := hprime_851, heq := rfl },
  { C := 125067215, D := 65691648, P := 7030496689, Q := 6692515200, lo := 13622575, hi := 27245147, k := 64546148065, N0 := 773141536582506803915008611916443935, pe := [(5, 1), (7, 1), (229, 1), (96461826148784379777293650894129, 1)], hprime := hprime_852, heq := rfl },
  { C := 125067215, D := 65691648, P := 186185206231, Q := 177234724800, lo := 1362345, hi := 2724686, k := 17092365124135, N0 := 542222602629131696199018848908293307865, pe := [(5, 1), (7, 1), (23, 1), (152119485649, 1), (308786210261, 1), (14339664524737, 1)], hprime := hprime_853, heq := rfl },
  { C := 125067215, D := 65691648, P := 66640164137, Q := 63436571520, lo := 1362409, hi := 2724815, k := 6117479861465, N0 := 69463936831475600382187702125347812135, pe := [(5, 1), (7, 2), (437681, 1), (647792051246302815942294960283, 1)], hprime := hprime_854, heq := rfl },
  { C := 125067215, D := 65691648, P := 8907323021, Q := 8479121280, lo := 1362529, hi := 2725056, k := 817608282365, N0 := 1241028288711138044822730888674520835, pe := [(5, 1), (7, 1), (17, 1), (37, 1), (743, 1), (8353, 1), (9083049818585942549243291, 1)], hprime := hprime_855, heq := rfl },
  { C := 125067215, D := 65691648, P := 127549945357, Q := 121418236800, lo := 1362738, hi := 2725473, k := 11706090322045, N0 := 254476586515696907581870660459117741955, pe := [(5, 1), (7, 1), (811, 1), (24623927, 1), (364084019440318282637717429, 1)], hprime := hprime_856, heq := rfl },
  { C := 125067215, D := 65691648, P := 10247945531, Q := 9755289600, lo := 13627863, hi := 27255722, k := 94048655435, N0 := 1642708887694828814421658461073008565, pe := [(5, 1), (7, 2), (131, 1), (1058951, 1), (1739057, 1), (730227679, 1), (38060567059, 1)], hprime := hprime_857, heq := rfl },
  { C := 125067215, D := 65691648, P := 87202526777, Q := 83010439680, lo := 1362830, hi := 2725657, k := 8002605269225, N0 := 118944787631376309092911690529920401175, pe := [(5, 2), (7, 1), (17, 1), (83, 1), (89, 1), (509, 1), (10531, 1), (37501, 1), (14279567, 1), (1885580437343, 1)], hprime := hprime_858, heq := rfl },
  { C := 125067215, D := 65691648, P := 20165252179, Q := 19195848000, lo := 1363285, hi := 2726566, k := 1849954796515, N0 := 6360548839662653265378648037912083485, pe := [(5, 1), (7, 1), (101, 1), (1799306602450538406047708072959571, 1)], hprime := hprime_859, heq := rfl },
  { C := 125067215, D := 65691648, P := 127546521611, Q := 121414977600, lo := 1363407, hi := 2726812, k := 11700029086235, N0 := 254462925085329970878548751527819617765, pe := [(5, 1), (7, 1), (103, 1), (33820342091, 1), (2087090349464422385493523, 1)], hprime := hprime_860, heq := rfl },
  { C := 125067215, D := 65691648, P := 186168158021, Q := 177218496000, lo := 1363903, hi := 2727802, k := 17071276434485, N0 := 542123308554297273164168724568669805515, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (71, 1), (8011261, 1), (7203645299, 1), (12642917308764859, 1)], hprime := hprime_861, heq := rfl },
  { C := 125067215, D := 65691648, P := 84381152039, Q := 80324643840, lo := 13639781, hi := 27279559, k := 773715995255, N0 := 111372480091625856453864640194571851145, pe := [(5, 1), (7, 1), (37, 1), (462409, 1), (185986680900822897093891549359, 1)], hprime := hprime_862, heq := rfl },
  { C := 125067215, D := 65691648, P := 186164748379, Q := 177215250240, lo := 1364215, hi := 2728426, k := 17067058696555, N0 := 542103450830419113953883315586842717845, pe := [(5, 1), (7, 1), (23, 1), (809, 1), (45657295212553, 1), (18231717801529651777, 1)], hprime := hprime_863, heq := rfl },
  { C := 125067215, D := 65691648, P := 8464566727, Q := 8057649600, lo := 1364697, hi := 2729390, k := 775733526295, N0 := 1120719019264938615659280598384361705, pe := [(5, 1), (7, 2), (13, 1), (43, 1), (10103981, 1), (809890545444728691082871, 1)], hprime := hprime_864, heq := rfl },
  { C := 125067215, D := 65691648, P := 18259054267, Q := 17381286720, lo := 1365562, hi := 2731121, k := 1672287072715, N0 := 5214874183831658383939847817168440885, pe := [(5, 1), (7, 1), (5243587, 1), (15055099, 1), (1887398896437332861047, 1)], hprime := hprime_865, heq := rfl },
  { C := 125067215, D := 65691648, P := 10498687427, Q := 9993984000, lo := 1367125, hi := 2734248, k := 960440858195, N0 := 1724079498259129056303214864946661805, pe := [(5, 1), (7, 1), (13, 1), (307, 1), (19960531, 1), (874046549, 1), (707458326670087, 1)], hprime := hprime_866, heq := rfl },
  { C := 125067215, D := 65691648, P := 66633232021, Q := 63429972480, lo := 1367449, hi := 2734896, k := 6094296402565, N0 := 69449485688092058434484512493903328635, pe := [(5, 1), (7, 1), (285300139, 1), (6955029978656172677602967899, 1)], hprime := hprime_867, heq := rfl },
  { C := 125067215, D := 65691648, P := 43607052199, Q := 41510730240, lo := 1368446, hi := 2736889, k := 3985409515255, N0 := 29744093315873811014505651671523451145, pe := [(5, 1), (7, 1), (59621, 1), (1105902691, 1), (12888919752463140295277, 1)], hprime := hprime_868, heq := rfl },
  { C := 125067215, D := 65691648, P := 186117013391, Q := 177169809600, lo := 1368600, hi := 2737197, k := 17008010365535, N0 := 541825480884230273893849145854679938465, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (795661, 1), (15960981854892200563013687261, 1)], hprime := hprime_869, heq := rfl },
  { C := 125067215, D := 65691648, P := 186113603749, Q := 177166563840, lo := 1368914, hi := 2737826, k := 17003792627605, N0 := 541805628615795741666986816303340914795, pe := [(5, 1), (7, 1), (23, 1), (1123, 1), (3049, 1), (52223, 1), (172993, 1), (21758056722951409123, 1)], hprime := hprime_870, heq := rfl },
  { C := 125067215, D := 65691648, P := 127515707897, Q := 121385644800, lo := 1369463, hi := 2738923, k := 11645477963945, N0 := 254339988714107640193698029177936820055, pe := [(5, 1), (7, 1), (11510423, 1), (25962217969, 1), (24317197811010211579, 1)], hprime := hprime_871, heq := rfl },
  { C := 125067215, D := 65691648, P := 66629765963, Q := 63426672960, lo := 1369984, hi := 2739965, k := 6082704673115, N0 := 69442260680156677502710954499145234085, pe := [(5, 1), (7, 1), (67453, 1), (104761, 1), (280772714795154989911006907, 1)], hprime := hprime_872, heq := rfl },
  { C := 125067215, D := 65691648, P := 186096555539, Q := 177150335040, lo := 1370489, hi := 2740974, k := 16982703937955, N0 := 541706372729066707516098247977133860445, pe := [(5, 1), (7, 1), (23, 1), (23459, 1), (28685245368174616663887397993811, 1)], hprime := hprime_873, heq := rfl },
  { C := 125067215, D := 65691648, P := 34045735513, Q := 32409054720, lo := 1370845, hi := 2741687, k := 3106120450825, N0 := 18130622558596354695501324278219619575, pe := [(5, 2), (7, 1), (89, 1), (773, 1), (1505931326623158791849422360877, 1)], hprime := hprime_874, heq := rfl },
  { C := 125067215, D := 65691648, P := 186076097687, Q := 177130860480, lo := 1372383, hi := 2744763, k := 16957397510375, N0 := 541587277666967845898562740732759136025, pe := [(5, 2), (7, 1), (23, 1), (29, 1), (71, 1), (10181, 1), (24920617, 1), (402408329, 1), (640073774423, 1)], hprime := hprime_875, heq := rfl },
  { C := 125067215, D := 65691648, P := 186065868761, Q := 177121123200, lo := 1373332, hi := 2746662, k := 16944744296585, N0 := 541527735045817679374875758598011031415, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (97, 1), (173, 2), (1361, 1), (136621525433, 1), (73305187161611, 1)], hprime := hprime_876, heq := rfl },
  { C := 125067215, D := 65691648, P := 186062459119, Q := 177117877440, lo := 1373649, hi := 2747295, k := 16940526558655, N0 := 541507888232826774131436508477160071745, pe := [(5, 1), (7, 1), (23, 2), (16189, 1), (20424707, 1), (22274255779, 1), (3971019415199, 1)], hprime := hprime_877, heq := rfl },
  { C := 125067215, D := 65691648, P := 28164959881, Q := 26810985600, lo := 1373712, hi := 2747420, k := 2564233136185, N0 := 12408107522220682556567059551807567815, pe := [(5, 1), (7, 1), (17, 1), (641, 1), (3598497644827, 1), (9040851382166997511, 1)], hprime := hprime_878, heq := rfl },
  { C := 125067215, D := 65691648, P := 186052230193, Q := 177108140160, lo := 1374600, hi := 2749198, k := 16927873344865, N0 := 541448349976031509194487989886802418335, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (1481, 1), (3613, 1), (4517, 1), (592093353020260410315301, 1)], hprime := hprime_879, heq := rfl },
  { C := 125067215, D := 65691648, P := 15444114479, Q := 14701659840, lo := 13755506, hi := 27511008, k := 140420326655, N0 := 3730894891206267325947315672433023745, pe := [(5, 1), (7, 1), (17, 1), (32411, 1), (328861761443, 1), (588288337533463627, 1)], hprime := hprime_880, heq := rfl },
  { C := 125067215, D := 65691648, P := 127484894183, Q := 121356312000, lo := 1375576, hi := 2751149, k := 11590926841655, N0 := 254217082046629488869930931285294598345, pe := [(5, 1), (7, 1), (31, 1), (47, 1), (4985137406542396095106009045696531, 1)], hprime := hprime_881, heq := rfl },
  { C := 125067215, D := 65691648, P := 121561813603, Q := 115717896000, lo := 13758871, hi := 27517738, k := 1104988890355, N0 := 231143311663800169222673168925275429645, pe := [(5, 1), (7, 1), (11503, 1), (742634587, 1), (773084552069399504147827, 1)], hprime := hprime_882, heq := rfl },
  { C := 125067215, D := 65691648, P := 473436307, Q := 450676800, lo := 1376422, hi := 2752842, k := 43018357795, N0 := 3505987747164893449179687655306205, pe := [(5, 1), (7, 1), (17, 1), (31, 1), (8221, 1), (13669, 1), (1691493536838858040481, 1)], hprime := hprime_883, heq := rfl },
  { C := 125067215, D := 65691648, P := 186031772341, Q := 177088665600, lo := 1376507, hi := 2753011, k := 16902566917285, N0 := 541329283282239507890752495680965626715, pe := [(5, 1), (7, 1), (23, 1), (1303, 1), (23269, 1), (93479, 1), (237262688605513284317971, 1)], hprime := hprime_884, heq := rfl },
  { C := 125067215, D := 65691648, P := 186014724131, Q := 177072436800, lo := 1378100, hi := 2756197, k := 16881478227635, N0 := 541230071039059489607248562798663084365, pe := [(5, 1), (7, 1), (23, 1), (1723, 1), (1497336087661111, 1), (260604234789509581, 1)], hprime := hprime_885, heq := rfl },
  { C := 125067215, D := 65691648, P := 186001085563, Q := 177059453760, lo := 1379378, hi := 2758752, k := 16864607275915, N0 := 541150707791047827360553111809406727285, pe := [(5, 1), (7, 1), (23, 1), (3299, 1), (203769901208929424260147762378363, 1)], hprime := hprime_886, heq := rfl },
  { C := 125067215, D := 65691648, P := 185990856637, Q := 177049716480, lo := 1380337, hi := 2760672, k := 16851954062125, N0 := 541091189173849619563927679168806104275, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (10340968737197317144078885411730647, 1)], hprime := hprime_887, heq := rfl },
  { C := 125067215, D := 65691648, P := 10495863757, Q := 9991296000, lo := 1380784, hi := 2761566, k := 950684189245, N0 := 1723152212372215292786094032401890755, pe := [(5, 1), (7, 1), (49232920353491865508174115211482593, 1)], hprime := hprime_888, heq := rfl },
  { C := 125067215, D := 65691648, P := 51032007797, Q := 48578745600, lo := 1381048, hi := 2762094, k := 4621444422245, N0 := 40735456127785159179858721849367225755, pe := [(5, 1), (7, 1), (47, 1), (257, 1), (4777268246437, 1), (20169444172265488091, 1)], hprime := hprime_889, heq := rfl },
  { C := 125067215, D := 65691648, P := 127454080469, Q := 121326979200, lo := 1381746, hi := 2763490, k := 11536375719365, N0 := 254094205082895516907247457849892952635, pe := [(5, 1), (7, 1), (131, 1), (337, 1), (332987, 1), (21740539, 1), (22715794642048966091, 1)], hprime := hprime_890, heq := rfl },
  { C := 125067215, D := 65691648, P := 127447232977, Q := 121320460800, lo := 1383125, hi := 2766248, k := 11524253247745, N0 := 254066903124796436384329153494243776255, pe := [(5, 1), (7, 1), (431, 1), (34949, 1), (31954033899467, 1), (15081423450287741, 1)], hprime := hprime_891, heq := rfl },
  { C := 125067215, D := 65691648, P := 87154298149, Q := 82964528640, lo := 1383438, hi := 2766873, k := 7879034512405, N0 := 118813254419843319121112136146083797995, pe := [(5, 1), (7, 1), (443, 1), (1251872950693843, 1), (6121147793496067193, 1)], hprime := hprime_892, heq := rfl },
  { C := 125067215, D := 65691648, P := 185949940933, Q := 177010767360, lo := 1384191, hi := 2768379, k := 16801341206965, N0 := 540853147437718550277964425189331996235, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (79, 1), (27749, 1), (18028522299899667524832092861, 1)], hprime := hprime_893, heq := rfl },
  { C := 125067215, D := 65691648, P := 51028513531, Q := 48575419200, lo := 1385534, hi := 2771066, k := 4606165697035, N0 := 40729877743205899110261107832487230965, pe := [(5, 1), (7, 1), (17, 1), (30562839431, 1), (2239764933933749563783537, 1)], hprime := hprime_894, heq := rfl },
  { C := 125067215, D := 65691648, P := 185932892723, Q := 176994538560, lo := 1385804, hi := 2771604, k := 16780252517315, N0 := 540753978838087547861845127750933965885, pe := [(5, 1), (7, 1), (23, 1), (577, 1), (1164201166535168084786042881365241, 1)], hprime := hprime_895, heq := rfl },
  { C := 125067215, D := 65691648, P := 127433537993, Q := 121307424000, lo := 1385892, hi := 2771782, k := 11500008304505, N0 := 254012303609152968577171600258092175495, pe := [(5, 1), (7, 1), (29, 1), (57559, 1), (4347859191458085262646699552887, 1)], hprime := hprime_896, heq := rfl },
  { C := 125067215, D := 65691648, P := 87143963443, Q := 82954690560, lo := 1387939, hi := 2775874, k := 7852555064515, N0 := 118785078198818936123751866504230906685, pe := [(5, 1), (7, 1), (17, 1), (1385568068567, 1), (144084431084821629124969, 1)], hprime := hprime_897, heq := rfl },
  { C := 125067215, D := 65691648, P := 185909025229, Q := 176971818240, lo := 1388068, hi := 2776133, k := 16750728351805, N0 := 540615158073846300032862733742543302595, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (797, 1), (2617163916713, 1), (7487462101999532273, 1)], hprime := hprime_898, heq := rfl },
  { C := 125067215, D := 65691648, P := 87140518541, Q := 82951411200, lo := 1389446, hi := 2778888, k := 7843728581885, N0 := 118775686867666593376465697565717306115, pe := [(5, 1), (7, 1), (90698812197841, 1), (37416047367406250488529, 1)], hprime := hprime_899, heq := rfl },
  { C := 125067215, D := 65691648, P := 24754616207, Q := 23564587200, lo := 1389702, hi := 2779400, k := 2227812057695, N0 := 9585166596010114244011031209724198305, pe := [(5, 1), (7, 1), (139, 1), (1970229516137741879550057802615457, 1)], hprime := hprime_900, heq := rfl },
  { C := 125067215, D := 65691648, P := 185888567377, Q := 176952343680, lo := 1390015, hi := 2780027, k := 16725421924225, N0 := 540496183031507232050634973968905986175, pe := [(5, 2), (7, 1), (23, 1), (983, 1), (73971459664283, 1), (1846753965110709043, 1)], hprime := hprime_901, heq := rfl },
  { C := 125067215, D := 65691648, P := 66602037499, Q := 63400276800, lo := 1390615, hi := 2781226, k := 5989970837515, N0 := 69384474146826991058395374244220010485, pe := [(5, 1), (7, 1), (53, 1), (149, 1), (43718707, 1), (6603650057, 1), (869522368852157, 1)], hprime := hprime_902, heq := rfl },
  { C := 125067215, D := 65691648, P := 50078073179, Q := 47670638400, lo := 13907165, hi := 27814328, k := 450352439915, N0 := 39226739403343215498653531946494664085, pe := [(5, 1), (7, 1), (17, 1), (53, 2), (83, 1), (439, 1), (643, 1), (1001751311817106914564497, 1)], hprime := hprime_903, heq := rfl },
  { C := 125067215, D := 65691648, P := 13797613519, Q := 13134320640, lo := 1391709, hi := 2783416, k := 1239936349855, N0 := 2977797918246103292897431880890632545, pe := [(5, 1), (7, 1), (897445853, 1), (94802310620646699829283879, 1)], hprime := hprime_904, heq := rfl },
  { C := 125067215, D := 65691648, P := 87133628737, Q := 82944852480, lo := 1392470, hi := 2784936, k := 7826075616625, N0 := 118756905319145585259644241101846149775, pe := [(5, 2), (7, 1), (311, 1), (874583077, 1), (48883787699, 1), (51038101964921, 1)], hprime := hprime_905, heq := rfl },
  { C := 125067215, D := 65691648, P := 127395876787, Q := 121271572800, lo := 1393562, hi := 2787122, k := 11433334710595, N0 := 253862185194946948123406835250309193405, pe := [(5, 1), (7, 1), (223, 1), (3671, 1), (1482688466565997, 1), (5975727883914083, 1)], hprime := hprime_906, heq := rfl },
  { C := 125067215, D := 65691648, P := 2271350677, Q := 2162160000, lo := 1393748, hi := 2787493, k := 203818605445, N0 := 80696676977511169153671573666194555, pe := [(5, 1), (7, 1), (13, 1), (177355334016508064074003458607021, 1)], hprime := hprime_907, heq := rfl },
  { C := 125067215, D := 65691648, P := 185847651673, Q := 176913394560, lo := 1393927, hi := 2787852, k := 16674809069065, N0 := 540258272226023210366825626321145414135, pe := [(5, 1), (7, 1), (23, 1), (349, 1), (1923003691918429622761841735290343, 1)], hprime := hprime_908, heq := rfl },
  { C := 125067215, D := 65691648, P := 127385605549, Q := 121261795200, lo := 1395670, hi := 2791336, k := 11415151003165, N0 := 253821251510225110258250246420602468835, pe := [(5, 1), (7, 1), (13, 1), (443, 1), (6287, 1), (38529167, 1), (5198520707298780643871, 1)], hprime := hprime_909, heq := rfl },
  { C := 125067215, D := 65691648, P := 185827193821, Q := 176893920000, lo := 1395892, hi := 2791782, k := 16649502641485, N0 := 540139336462878256665244038447022158515, pe := [(5, 1), (7, 1), (23, 2), (1373081, 1), (5432508883, 1), (3910979030716521587, 1)], hprime := hprime_910, heq := rfl },
  { C := 125067215, D := 65691648, P := 127382181803, Q := 121258536000, lo := 1396374, hi := 2792744, k := 11409089767355, N0 := 253807607682076946509644559389891352645, pe := [(5, 1), (7, 1), (193, 1), (20562355523, 1), (1827285543799598663070973, 1)], hprime := hprime_911, heq := rfl },
  { C := 125067215, D := 65691648, P := 15524602481, Q := 14778288000, lo := 1396451, hi := 2792899, k := 1390396487585, N0 := 3769886249690703591737288229141432415, pe := [(5, 1), (7, 1), (3213827, 1), (71595103793, 1), (468116968449889079, 1)], hprime := hprime_912, heq := rfl },
  { C := 125067215, D := 65691648, P := 87123294031, Q := 82935014400, lo := 1397031, hi := 2794059, k := 7799596168735, N0 := 118728735780823266528789259938929527265, pe := [(5, 1), (7, 2), (509, 1), (9323, 1), (102121290085273360569140541571, 1)], hprime := hprime_913, heq := rfl },
  { C := 125067215, D := 65691648, P := 185810145611, Q := 176877691200, lo := 1397535, hi := 2795066, k := 16628413951835, N0 := 540040233328570778050201694174480896165, pe := [(5, 1), (7, 1), (23, 1), (461, 1), (92467, 1), (81320991820687, 1), (193526247674537, 1)], hprime := hprime_914, heq := rfl },
  { C := 125067215, D := 65691648, P := 10492475353, Q := 9988070400, lo := 1397550, hi := 2795097, k := 938976186505, N0 := 1722039798561693635321407757376581495, pe := [(5, 1), (7, 1), (71951300891, 1), (683811640546960285186727, 1)], hprime := hprime_915, heq := rfl },
  { C := 125067215, D := 65691648, P := 15040834297, Q := 14317776000, lo := 1398114, hi := 2796226, k := 1345467423145, N0 := 3538597140353578159172983144434656855, pe := [(5, 1), (23, 1), (89, 1), (3607, 1), (95851106980241512132558378099, 1)], hprime := hprime_916, heq := rfl },
  { C := 125067215, D := 65691648, P := 434653321, Q := 413758224, lo := 1398595, hi := 2797187, k := 38868255289, N0 := 2955107425118996400590752604323271, pe := [(23, 1), (4290695951, 1), (29944543494620807024927, 1)], hprime := hprime_917, heq := rfl },
  { C := 125067215, D := 65691648, P := 51018030733, Q := 48565440000, lo := 1399173, hi := 2798343, k := 4560329521405, N0 := 40713144881366259828313602471683278595, pe := [(5, 1), (7, 1), (11641190342797, 1), (99923863165413358146661, 1)], hprime := hprime_918, heq := rfl },
  { C := 125067215, D := 65691648, P := 43589475089, Q := 41493997440, lo := 1399578, hi := 2799152, k := 3895189655105, N0 := 29720119195238065688304468236862927295, pe := [(5, 1), (7, 1), (71, 1), (79, 1), (991, 1), (1217, 1), (3330802591, 1), (37686337746875309, 1)], hprime := hprime_919, heq := rfl },
  { C := 125067215, D := 65691648, P := 185776049191, Q := 176845233600, lo := 1400831, hi := 2801659, k := 16586236572535, N0 := 539842054337173955737232402781838691465, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (101, 1), (35125354797053, 1), (11119360696720444213, 1)], hprime := hprime_920, heq := rfl },
  { C := 125067215, D := 65691648, P := 7872639133, Q := 7494177600, lo := 1400916, hi := 2801829, k := 702833045005, N0 := 969455675453567256904746868252266995, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (41, 1), (43, 1), (5888040889, 1), (10802886924626879333, 1)], hprime := hprime_921, heq := rfl },
  { C := 125067215, D := 65691648, P := 185769229907, Q := 176838742080, lo := 1401493, hi := 2802982, k := 16577801096675, N0 := 539802422903249492861377008047700701725, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (59, 1), (76667, 1), (2280683976717412121194754561, 1)], hprime := hprime_922, heq := rfl },
  { C := 125067215, D := 65691648, P := 185759000981, Q := 176829004800, lo := 1402486, hi := 2804969, k := 16565147882885, N0 := 539742978480084612039305455661737749115, pe := [(5, 1), (7, 1), (23, 1), (250501, 1), (2676588804136310148942540047443, 1)], hprime := hprime_923, heq := rfl },
  { C := 125067215, D := 65691648, P := 185755591339, Q := 176825759040, lo := 1402817, hi := 2805632, k := 16560930144955, N0 := 539723164399755468696404682123815173445, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (2466827854229093, 1), (5128146982185919481, 1)], hprime := hprime_924, heq := rfl },
  { C := 125067215, D := 65691648, P := 185738543129, Q := 176809530240, lo := 1404477, hi := 2808951, k := 16539841455305, N0 := 539624099453553378965323893864690359095, pe := [(5, 1), (7, 1), (23, 1), (811, 1), (3677, 1), (2700186787, 1), (83250560216071352711, 1)], hprime := hprime_925, heq := rfl },
  { C := 125067215, D := 65691648, P := 173617265819, Q := 165270853440, lo := 14047139, hi := 28094275, k := 1545783114155, N0 := 471490356152346807027171987321626396245, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (411054691, 1), (49133683852714886122593431, 1)], hprime := hprime_926, heq := rfl },
  { C := 125067215, D := 65691648, P := 185735133487, Q := 176806284480, lo := 1404809, hi := 2809616, k := 16535623717375, N0 := 539604287555401686415792352098963009025, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (97, 1), (853, 1), (218514511, 1), (1429149289, 1), (273072056161, 1)], hprime := hprime_927, heq := rfl },
  { C := 125067215, D := 65691648, P := 28157759789, Q := 26804131200, lo := 1405261, hi := 2810519, k := 2506023217565, N0 := 12401764111755957850748379522211534435, pe := [(5, 1), (7, 1), (17, 1), (71, 1), (283, 1), (16289887, 1), (63680086536741280573403, 1)], hprime := hprime_928, heq := rfl },
  { C := 125067215, D := 65691648, P := 185728314203, Q := 176799792960, lo := 1405475, hi := 2810947, k := 16527188241515, N0 := 539564664850187026713413884453605921685, pe := [(5, 1), (7, 1), (23, 1), (197641, 1), (10416269, 1), (325580503715195619549773, 1)], hprime := hprime_929, heq := rfl },
  { C := 125067215, D := 65691648, P := 127334249359, Q := 121212907200, lo := 1406308, hi := 2812613, k := 11324232466015, N0 := 253616632592856219867606676367469805985, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (552887, 1), (5226077, 1), (3759859971986242019587, 1)], hprime := hprime_930, heq := rfl },
  { C := 125067215, D := 65691648, P := 127330825613, Q := 121209648000, lo := 1407023, hi := 2814043, k := 11318171230205, N0 := 253602994265401422667349808680692129795, pe := [(5, 1), (7, 1), (66125124215104873, 1), (109577107372740149369, 1)], hprime := hprime_931, heq := rfl },
  { C := 125067215, D := 65691648, P := 185704446709, Q := 176777072640, lo := 1407809, hi := 2815615, k := 16497664076005, N0 := 539425996838367334420277714498881050395, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (115838856653813, 1), (156343563334940841319, 1)], hprime := hprime_932, heq := rfl },
  { C := 125067215, D := 65691648, P := 127323978121, Q := 121203129600, lo := 1408456, hi := 2816909, k := 11306048758585, N0 := 253575718710630501576505837175923465415, pe := [(5, 1), (7, 1), (47, 1), (59, 1), (61, 1), (173, 1), (174272963031179, 1), (1420639212082819, 1)], hprime := hprime_933, heq := rfl },
  { C := 125067215, D := 65691648, P := 173613856177, Q := 165267607680, lo := 14085295, hi := 28170588, k := 1541565376225, N0 := 471471837194334709548910270581570214175, pe := [(5, 2), (7, 1), (23, 1), (2927, 1), (11062897, 1), (3617414538495662930436713, 1)], hprime := hprime_934, heq := rfl },
  { C := 125067215, D := 65691648, P := 185694217783, Q := 176767335360, lo := 1408812, hi := 2817621, k := 16485010862215, N0 := 539366573145888236135213863948772740985, pe := [(5, 1), (7, 1), (23, 1), (18174929, 1), (36865100697717574251927532213, 1)], hprime := hprime_935, heq := rfl },
  { C := 125067215, D := 65691648, P := 12925105421, Q := 12303756528, lo := 1409036, hi := 2818069, k := 1147244283773, N0 := 2613096537024614786939474524049340547, pe := [(7, 1), (17, 1), (23, 1), (31, 1), (719, 1), (3637, 1), (180337, 1), (65307330366577005191, 1)], hprime := hprime_936, heq := rfl },
  { C := 125067215, D := 65691648, P := 185683988857, Q := 176757598080, lo := 1409817, hi := 2819630, k := 16472357648425, N0 := 539307152726675314040203861056957269975, pe := [(5, 2), (7, 1), (23, 1), (71, 1), (1887174010066224526428847383630329, 1)], hprime := hprime_937, heq := rfl },
  { C := 125067215, D := 65691648, P := 185666940647, Q := 176741369280, lo := 1411494, hi := 2822986, k := 16451268958775, N0 := 539208125968578613193084628811248903625, pe := [(5, 3), (7, 1), (23, 1), (59, 1), (454117802689612475581079801083271, 1)], hprime := hprime_938, heq := rfl },
  { C := 125067215, D := 65691648, P := 127300011899, Q := 121180315200, lo := 1413495, hi := 2826988, k := 11263620107915, N0 := 253480265820388347510084457531493364085, pe := [(5, 1), (7, 1), (30828312310073, 1), (234923444277796839750847, 1)], hprime := hprime_939, heq := rfl },
  { C := 125067215, D := 65691648, P := 1271274659, Q := 1210160640, lo := 1413647, hi := 2827291, k := 112471464755, N0 := 25279358299795913318823062812861645, pe := [(5, 1), (13, 1), (17, 1), (23, 1), (3919777, 1), (48377051, 1), (70103981, 1), (74822549, 1)], hprime := hprime_940, heq := rfl },
  { C := 125067215, D := 65691648, P := 185643073153, Q := 176718648960, lo := 1413850, hi := 2827697, k := 16421744793265, N0 := 539069503782485387560702326072623769935, pe := [(5, 1), (7, 1), (23, 1), (55469, 1), (12072537047608045354653409476943, 1)], hprime := hprime_941, heq := rfl },
  { C := 125067215, D := 65691648, P := 8068938949, Q := 7681040640, lo := 1414110, hi := 2828217, k := 713636692405, N0 := 1018404065399967819628280296057617995, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (52321, 1), (5669537, 1), (443849951155571419021, 1)], hprime := hprime_942, heq := rfl },
  { C := 125067215, D := 65691648, P := 185632844227, Q := 176708911680, lo := 1414862, hi := 2829722, k := 16409091579475, N0 := 539010099729603346415961561472272490925, pe := [(5, 2), (7, 1), (23, 1), (199, 1), (1306373, 1), (17414904553, 1), (29579419548344207, 1)], hprime := hprime_943, heq := rfl },
  { C := 125067215, D := 65691648, P := 185626024943, Q := 176702420160, lo := 1415538, hi := 2831073, k := 16400656103615, N0 := 538970498846163194647275411548867659585, pe := [(5, 1), (7, 1), (23, 1), (701, 1), (2454437, 1), (389134025466747570486700381, 1)], hprime := hprime_944, heq := rfl },
  { C := 125067215, D := 65691648, P := 127289740661, Q := 121170537600, lo := 1415667, hi := 2831330, k := 11245436400485, N0 := 253439362939549362315681257027813903515, pe := [(5, 1), (7, 1), (191, 1), (230501, 1), (212258573350361, 1), (774880267974979, 1)], hprime := hprime_945, heq := rfl },
  { C := 125067215, D := 65691648, P := 185622615301, Q := 176699174400, lo := 1415876, hi := 2831750, k := 16396438365685, N0 := 538950698949987481461274644530214050315, pe := [(5, 1), (7, 1), (23, 1), (11317, 1), (5056148621, 1), (11700435101694853519519, 1)], hprime := hprime_946, heq := rfl },
  { C := 125067215, D := 65691648, P := 538201957, Q := 512328960, lo := 1416145, hi := 2832286, k := 47531512405, N0 := 4530830444267059855216374417108395, pe := [(5, 1), (13, 1), (69705083757954767003328837186283, 1)], hprime := hprime_947, heq := rfl },
  { C := 125067215, D := 65691648, P := 173607036893, Q := 165261116160, lo := 14162238, hi := 28324473, k := 1533129900365, N0 := 471434800369399239989071452987555462835, pe := [(5, 1), (7, 1), (23, 1), (131441, 1), (194038730297, 1), (22961829037357754911, 1)], hprime := hprime_948, heq := rfl },
  { C := 125067215, D := 65691648, P := 28972107119, Q := 27579330240, lo := 1416329, hi := 2832656, k := 2558348667455, N0 := 13129477077265150641429839976012010945, pe := [(5, 1), (7, 2), (31, 1), (1237, 1), (992269, 1), (1408382201185354912470227, 1)], hprime := hprime_949, heq := rfl },
  { C := 125067215, D := 65691648, P := 185615796017, Q := 176692682880, lo := 1416553, hi := 2833103, k := 16388002889825, N0 := 538911100248724780485957726379004444575, pe := [(5, 2), (7, 1), (23, 1), (43, 1), (53, 1), (252877, 1), (2866691, 1), (75027077, 1), (1080186334363, 1)], hprime := hprime_950, heq := rfl },
  { C := 125067215, D := 65691648, P := 127282893169, Q := 121164019200, lo := 1417118, hi := 2834233, k := 11233313928865, N0 := 253412096185887827702195396473338743135, pe := [(5, 1), (7, 1), (2341697, 1), (395998243, 1), (7807919703639417277991, 1)], hprime := hprime_951, heq := rfl },
  { C := 125067215, D := 65691648, P := 185602157449, Q := 176679699840, lo := 1417909, hi := 2835814, k := 16371131938105, N0 := 538831907210554280122062353620975684295, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (18121, 1), (2172832970757808574960072238067, 1)], hprime := hprime_952, heq := rfl },
  { C := 125067215, D := 65691648, P := 12707746871, Q := 12096839328, lo := 14188591, hi := 28377179, k := 112014130823, N0 := 2525946219076540962540667621010309497, pe := [(7, 1), (17, 1), (23, 1), (29, 1), (104623, 1), (417023, 1), (99977291, 1), (7295629356551, 1)], hprime := hprime_953, heq := rfl },
  { C := 125067215, D := 65691648, P := 185591928523, Q := 176669962560, lo := 1418927, hi := 2837851, k := 16358478724315, N0 := 538772516250736943737536979653795758885, pe := [(5, 1), (7, 1), (13, 1), (23, 2), (71, 1), (69645864285773, 1), (452673096279388921, 1)], hprime := hprime_954, heq := rfl },
  { C := 125067215, D := 65691648, P := 43578928823, Q := 41483957760, lo := 1418958, hi := 2837914, k := 3841057739015, N0 := 29705739362354231796253230858588008185, pe := [(5, 1), (7, 1), (3361, 1), (36691, 1), (3566007877643, 1), (1930020681181987, 1)], hprime := hprime_955, heq := rfl },
  { C := 125067215, D := 65691648, P := 87071620501, Q := 82885824000, lo := 1420312, hi := 2840622, k := 7667198929285, N0 := 118587938209477154873304017716368430715, pe := [(5, 1), (7, 1), (109, 1), (9901, 1), (317431, 1), (44848876321, 1), (220529154285511, 1)], hprime := hprime_956, heq := rfl },
  { C := 125067215, D := 65691648, P := 28154159743, Q := 26800704000, lo := 1421592, hi := 2843180, k := 2476918258255, N0 := 12398593014731956077407496666167821745, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (3931, 1), (9044460108659, 1), (25482492865468013, 1)], hprime := hprime_957, heq := rfl },
  { C := 125067215, D := 65691648, P := 87068175599, Q := 82882544640, lo := 1421893, hi := 2843783, k := 7658372446655, N0 := 118578554674810553770274018669947143745, pe := [(5, 1), (7, 1), (84143, 1), (123081745921217, 1), (327134590537764197, 1)], hprime := hprime_958, heq := rfl },
  { C := 125067215, D := 65691648, P := 121541271127, Q := 115698340800, lo := 14224709, hi := 28449416, k := 1068621475495, N0 := 231065196867371152775924547697254748505, pe := [(5, 1), (7, 1), (31, 1), (179, 1), (1289, 1), (368180346455737, 1), (2506907145507199, 1)], hprime := hprime_959, heq := rfl },
  { C := 125067215, D := 65691648, P := 51000559403, Q := 48548808000, lo := 1422524, hi := 2845044, k := 4483935895355, N0 := 40685264417960664114552215836463464645, pe := [(5, 1), (7, 1), (7855009, 1), (1080229779353, 1), (136995488705761711, 1)], hprime := hprime_960, heq := rfl },
  { C := 125067215, D := 65691648, P := 7870574359, Q := 7492212000, lo := 1423790, hi := 2847577, k := 691360211815, N0 := 968947208576627877733727649508908185, pe := [(5, 1), (7, 1), (13, 1), (47, 1), (227, 1), (3769, 1), (820711, 1), (4173535523, 1), (15461246279, 1)], hprime := hprime_961, heq := rfl },
  { C := 125067215, D := 65691648, P := 185530554967, Q := 176611538880, lo := 1425072, hi := 2850140, k := 16282559441575, N0 := 538416239230422625421515536674865812825, pe := [(5, 2), (7, 1), (23, 1), (1668539, 1), (80170742036409608068137080147, 1)], hprime := hprime_962, heq := rfl },
  { C := 125067215, D := 65691648, P := 185520326041, Q := 176601801600, lo := 1426101, hi := 2852200, k := 16269906227785, N0 := 538356871183468522367367096315735756215, pe := [(5, 1), (7, 1), (23, 1), (1583, 1), (10177, 1), (41512003154201784168009711493, 1)], hprime := hprime_963, heq := rfl },
  { C := 125067215, D := 65691648, P := 10486828013, Q := 9982694400, lo := 1426441, hi := 2852880, k := 919462848605, N0 := 1720186573735126894106588145130559395, pe := [(5, 1), (7, 1), (59, 1), (2411, 1), (188490779, 1), (1833024112608708594907, 1)], hprime := hprime_964, heq := rfl },
  { C := 125067215, D := 65691648, P := 87057840893, Q := 82872706560, lo := 1426657, hi := 2853311, k := 7631892998765, N0 := 118550406298378105216685784356995372435, pe := [(5, 1), (7, 1), (37, 1), (3943, 1), (81382233817, 1), (285283658211024052403, 1)], hprime := hprime_965, heq := rfl },
  { C := 125067215, D := 65691648, P := 127231536979, Q := 121115131200, lo := 1428105, hi := 2856207, k := 11142395391715, N0 := 253207642289319933762016406738209280285, pe := [(5, 1), (7, 1), (1187, 1), (171823, 1), (35471270860414388272127436251, 1)], hprime := hprime_966, heq := rfl },
  { C := 125067215, D := 65691648, P := 185489639263, Q := 176572589760, lo := 1429200, hi := 2858397, k := 16231946586415, N0 := 538178786682203270345244861188102616785, pe := [(5, 1), (7, 1), (23, 1), (20565527, 1), (32508044973700649354509392331, 1)], hprime := hprime_967, heq := rfl },
  { C := 125067215, D := 65691648, P := 87050951089, Q := 82866147840, lo := 1429851, hi := 2859700, k := 7614240033505, N0 := 118531642570395935143878430503620932895, pe := [(5, 1), (7, 2), (3533, 1), (34403, 1), (763549, 1), (42405842357, 1), (122932201253, 1)], hprime := hprime_968, heq := rfl },
  { C := 125067215, D := 65691648, P := 185482819979, Q := 176566098240, lo := 1429890, hi := 2859778, k := 16223511110555, N0 := 538139216349247429683727956075430943845, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (12950784942336797, 1), (1779937168519691833, 1)], hprime := hprime_969, heq := rfl },
  { C := 125067215, D := 65691648, P := 127221265741, Q := 121105353600, lo := 1430324, hi := 2860645, k := 11124211684285, N0 := 253166761411254414761008483610263579715, pe := [(5, 1), (7, 1), (7233336040321554707457385246007530849, 1)], hprime := hprime_970, heq := rfl },
  { C := 125067215, D := 65691648, P := 121537847381, Q := 115695081600, lo := 14305449, hi := 28610896, k := 1062560239685, N0 := 231052179018128102229414502006169104315, pe := [(5, 1), (7, 1), (113, 1), (277, 1), (16693, 1), (12634248607157320964351694913, 1)], hprime := hprime_971, heq := rfl },
  { C := 125067215, D := 65691648, P := 185472591053, Q := 176556360960, lo := 1430928, hi := 2861852, k := 16210857896765, N0 := 538079863577535482183164138121667466435, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (8461040389614521301724414468459273, 1)], hprime := hprime_972, heq := rfl },
  { C := 125067215, D := 65691648, P := 185469181411, Q := 176553115200, lo := 1431274, hi := 2862544, k := 16206640158835, N0 := 538060080047690649947432609394478049165, pe := [(5, 1), (7, 1), (23, 1), (43, 2), (67, 1), (5395394161959876185994896200091, 1)], hprime := hprime_973, heq := rfl },
  { C := 125067215, D := 65691648, P := 127210994503, Q := 121095576000, lo := 1432550, hi := 2865097, k := 11106027976855, N0 := 253125883833604915689009852088677943145, pe := [(5, 1), (7, 1), (1711055760611, 1), (4226728477246725098010977, 1)], hprime := hprime_974, heq := rfl },
  { C := 125067215, D := 65691648, P := 6741411301, Q := 6417331200, lo := 1433910, hi := 2867817, k := 587994038485, N0 := 710867911218184252496641741024329515, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (569, 1), (417217, 1), (8939670193, 1), (14348261163683, 1)], hprime := hprime_975, heq := rfl },
  { C := 125067215, D := 65691648, P := 7328722243, Q := 6976408320, lo := 1434667, hi := 2869330, k := 638882859475, N0 := 840124762305811457741680279147066925, pe := [(5, 2), (7, 1), (17, 1), (1607, 1), (7561, 1), (23241368714788012455678029, 1)], hprime := hprime_976, heq := rfl },
  { C := 125067215, D := 65691648, P := 185431675349, Q := 176517411840, lo := 1435093, hi := 2870182, k := 16160245041605, N0 := 537842485223349454081447342889541940795, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (461, 1), (998897, 1), (2412720237859, 1), (5954005747973, 1)], hprime := hprime_977, heq := rfl },
  { C := 125067215, D := 65691648, P := 185418036781, Q := 176504428800, lo := 1436487, hi := 2872970, k := 16143374089885, N0 := 537763370743567182278844313930541302115, pe := [(5, 1), (7, 1), (23, 1), (4523, 1), (147696005301699438831986221954741, 1)], hprime := hprime_978, heq := rfl },
  { C := 125067215, D := 65691648, P := 127187028281, Q := 121072761600, lo := 1437773, hi := 2875543, k := 11063599326185, N0 := 253030515654040606467160290340822817815, pe := [(5, 1), (7, 1), (37, 2), (47, 1), (516349, 1), (33593393, 1), (6477483854969982359, 1)], hprime := hprime_979, heq := rfl },
  { C := 125067215, D := 65691648, P := 14213001001, Q := 13529738880, lo := 1438073, hi := 2876143, k := 1236086466265, N0 := 3159794460530449930683852726600816935, pe := [(5, 1), (7, 1), (19, 1), (2503, 1), (87881, 1), (30758033, 1), (702300196299584881, 1)], hprime := hprime_980, heq := rfl },
  { C := 125067215, D := 65691648, P := 185400988571, Q := 176488200000, lo := 1438233, hi := 2876464, k := 16122285400235, N0 := 537664485827004783000725146877522599765, pe := [(5, 1), (7, 1), (23, 1), (667906193573918985094068505437916273, 1)], hprime := hprime_981, heq := rfl },
  { C := 125067215, D := 65691648, P := 127180180789, Q := 121066243200, lo := 1439273, hi := 2878542, k := 11051476854565, N0 := 253003270903152538047069707162081417435, pe := [(5, 1), (7, 1), (41, 1), (176308899584078423726180980600753601, 1)], hprime := hprime_982, heq := rfl },
  { C := 125067215, D := 65691648, P := 50074578913, Q := 47667312000, lo := 14394546, hi := 28789090, k := 435073714705, N0 := 39221265300129367600518737317154125295, pe := [(5, 1), (7, 1), (1120607580003696217157678209061546437, 1)], hprime := hprime_983, heq := rfl },
  { C := 125067215, D := 65691648, P := 87030281677, Q := 82846471680, lo := 1439524, hi := 2879045, k := 7561281137725, N0 := 118475360296718843947463420248745972675, pe := [(5, 2), (7, 1), (109, 1), (4679, 1), (15809, 1), (56809, 1), (1478049239469964156511, 1)], hprime := hprime_984, heq := rfl },
  { C := 125067215, D := 65691648, P := 185380530719, Q := 176468725440, lo := 1440336, hi := 2880668, k := 16096978972655, N0 := 537545835929105883230512921160973897745, pe := [(5, 1), (7, 1), (23, 1), (1249, 1), (29852023, 1), (17909498117326835002528267, 1)], hprime := hprime_985, heq := rfl },
  { C := 125067215, D := 65691648, P := 127169909551, Q := 121056465600, lo := 1441528, hi := 2883053, k := 11033293147135, N0 := 252962406527167118691108242065936036865, pe := [(5, 1), (7, 1), (5393, 1), (637653078501917, 1), (2101711297978508119, 1)], hprime := hprime_986, heq := rfl },
  { C := 125067215, D := 65691648, P := 66536182397, Q := 63337585920, lo := 1442270, hi := 2884536, k := 5769727977965, N0 := 69247327532511682948490167523641775635, pe := [(5, 1), (7, 1), (325054157177, 1), (6086662879626355081431193, 1)], hprime := hprime_987, heq := rfl },
  { C := 125067215, D := 65691648, P := 185360072867, Q := 176449250880, lo := 1442444, hi := 2884886, k := 16071672545075, N0 := 537427199124271688220516086077596549325, pe := [(5, 2), (7, 1), (23, 1), (2617, 1), (48989, 1), (3922157, 1), (265537881730001887973, 1)], hprime := hprime_988, heq := rfl },
  { C := 125067215, D := 65691648, P := 127156214567, Q := 121043428800, lo := 1444547, hi := 2889091, k := 11009048203895, N0 := 252907925826500368328285186658746740105, pe := [(5, 1), (7, 1), (7643, 1), (17388521, 1), (54371071488469403178766001, 1)], hprime := hprime_989, heq := rfl },
  { C := 125067215, D := 65691648, P := 185329386089, Q := 176420039040, lo := 1445620, hi := 2891237, k := 16033712903705, N0 := 537249268466516717130924690889726814695, pe := [(5, 1), (7, 1), (23, 1), (14551, 1), (13045441, 1), (55794881809, 1), (63013555459021, 1)], hprime := hprime_990, heq := rfl },
  { C := 125067215, D := 65691648, P := 185325976447, Q := 176416793280, lo := 1445974, hi := 2891944, k := 16029495165775, N0 := 537229500211914040448777784567903976625, pe := [(5, 3), (7, 1), (13, 1), (23, 1), (37, 1), (47, 1), (6649063, 1), (177590848100734548476413, 1)], hprime := hprime_991, heq := rfl },
  { C := 125067215, D := 65691648, P := 18251557991, Q := 17374150080, lo := 1448982, hi := 2897961, k := 1575363698615, N0 := 5210592897791081771656705238568640585, pe := [(5, 1), (7, 1), (148874082794030907761620149673389731, 1)], hprime := hprime_992, heq := rfl },
  { C := 125067215, D := 65691648, P := 15031904579, Q := 14309275200, lo := 1449157, hi := 2898312, k := 1297305781715, N0 := 3534396580258479418084999911616330285, pe := [(5, 1), (23, 1), (467, 1), (1151, 1), (4999, 1), (4266103169, 1), (2681085988719917, 1)], hprime := hprime_993, heq := rfl },
  { C := 125067215, D := 65691648, P := 10482310141, Q := 9978393600, lo := 1450453, hi := 2900902, k := 903852178285, N0 := 1718704712245745920238424216850285715, pe := [(5, 1), (7, 1), (23, 1), (57327289, 1), (930979978087, 1), (40004020556441, 1)], hprime := hprime_994, heq := rfl },
  { C := 125067215, D := 65691648, P := 87006167363, Q := 82823516160, lo := 1450982, hi := 2901960, k := 7499495759315, N0 := 118409714536481344447534276384258531885, pe := [(5, 1), (7, 1), (41, 1), (167, 1), (449, 1), (3337991, 1), (8878201, 1), (37133209378840607, 1)], hprime := hprime_995, heq := rfl },
  { C := 125067215, D := 65691648, P := 185274831817, Q := 176368106880, lo := 1451303, hi := 2902602, k := 15966229096825, N0 := 536933020036422906083958825184465917575, pe := [(5, 2), (7, 1), (23, 1), (2341, 1), (18987429473, 1), (3001142663291594826611, 1)], hprime := hprime_996, heq := rfl },
  { C := 125067215, D := 65691648, P := 14815039999, Q := 14102827200, lo := 14513474, hi := 29026945, k := 127665918415, N0 := 3433148940050823676940737142716673585, pe := [(5, 1), (7, 1), (23, 1), (179, 1), (1291, 1), (67987, 1), (271451104637095136425279, 1)], hprime := hprime_997, heq := rfl },
  { C := 125067215, D := 65691648, P := 50979593807, Q := 48528849600, lo := 1451617, hi := 2903230, k := 4392263544095, N0 := 40651820467313724355687903668297863905, pe := [(5, 1), (7, 1), (438793, 1), (1426367597, 1), (1855755684276144545023, 1)], hprime := hprime_998, heq := rfl },
  { C := 125067215, D := 65691648, P := 127118553361, Q := 121007577600, lo := 1452919, hi := 2905834, k := 10942374609985, N0 := 252758134153480320846440290680610094015, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (13003, 1), (197273, 1), (367771, 1), (34638264997837505401, 1)], hprime := hprime_999, heq := rfl },
  { C := 125067215, D := 65691648, P := 31773284929, Q := 30245846400, lo := 1454076, hi := 2908149, k := 2732870231665, N0 := 15791067555764020401894504421373352335, pe := [(5, 1), (7, 1), (23, 1), (29, 1), (5614914490117, 1), (120468767312693691379, 1)], hprime := hprime_1000, heq := rfl },
  { C := 125067215, D := 65691648, P := 24743710289, Q := 23554204800, lo := 1455152, hi := 2910302, k := 2126670945665, N0 := 9576722445679718265021953302696862335, pe := [(5, 1), (7, 1), (41, 1), (321169, 1), (115163479, 1), (3326806603, 1), (54236174497, 1)], hprime := hprime_1001, heq := rfl },
  { C := 125067215, D := 65691648, P := 121527576143, Q := 115685304000, lo := 14553292, hi := 29106582, k := 1044376532255, N0 := 231013127670676297209223892670485547745, pe := [(5, 1), (7, 1), (4567, 1), (686011, 1), (2106718575291998472689234711, 1)], hprime := hprime_1002, heq := rfl },
  { C := 125067215, D := 65691648, P := 185227096829, Q := 176322666240, lo := 1456315, hi := 2912626, k := 15907180765805, N0 := 536656379036301599185786804719195528595, pe := [(5, 1), (7, 1), (23, 1), (10333, 1), (23105959, 1), (2091267859, 1), (1335181558098823, 1)], hprime := hprime_1003, heq := rfl },
  { C := 125067215, D := 65691648, P := 185216867903, Q := 176312928960, lo := 1457394, hi := 2914784, k := 15894527552015, N0 := 536597108096244056436569178222753011185, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (10133, 1), (455681, 1), (329082888097, 1), (23088439615603, 1)], hprime := hprime_1004, heq := rfl },
  { C := 125067215, D := 65691648, P := 185206638977, Q := 176303191680, lo := 1458474, hi := 2916945, k := 15881874338225, N0 := 536537840429452689877405399384603332175, pe := [(5, 2), (7, 1), (23, 1), (133301326814770854627926807300522567, 1)], hprime := hprime_1005, heq := rfl },
  { C := 125067215, D := 65691648, P := 86988942853, Q := 82807119360, lo := 1459282, hi := 2918561, k := 7455363346165, N0 := 118362835845577047153665130612613665035, pe := [(5, 1), (7, 1), (19, 1), (28163, 1), (343591, 1), (18393866153608291826082263, 1)], hprime := hprime_1006, heq := rfl },
  { C := 125067215, D := 65691648, P := 43557836291, Q := 41463878400, lo := 1459406, hi := 2918810, k := 3732793906835, N0 := 29676990135456193945407069637711309165, pe := [(5, 1), (7, 1), (227, 1), (101212663, 1), (36905500468918074053907619, 1)], hprime := hprime_1007, heq := rfl },
  { C := 125067215, D := 65691648, P := 185196410051, Q := 176293454400, lo := 1459556, hi := 2919110, k := 15869221124435, N0 := 536478576035927499508295468204746491565, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (39201941982895688674336534030306649, 1)], hprime := hprime_1008, heq := rfl },
  { C := 125067215, D := 65691648, P := 10480615939, Q := 9976780800, lo := 1459672, hi := 2919341, k := 897998176915, N0 := 1718149178814115484415792105759391085, pe := [(5, 1), (7, 1), (10613, 1), (60589, 1), (1047650251, 1), (72869292724192733, 1)], hprime := hprime_1009, heq := rfl },
  { C := 125067215, D := 65691648, P := 6669617641, Q := 6348988800, lo := 1460001, hi := 2919998, k := 571336344985, N0 := 695807539027661742833519386564967015, pe := [(5, 1), (7, 1), (313, 1), (63515065178243883417025959522133, 1)], hprime := hprime_1010, heq := rfl },
  { C := 125067215, D := 65691648, P := 857410327, Q := 816192000, lo := 1460582, hi := 2921161, k := 73418702695, N0 := 11499121838309557943482780203057305, pe := [(5, 1), (13, 1), (73, 1), (1848199453, 1), (1311232247459126033413, 1)], hprime := hprime_1011, heq := rfl },
  { C := 125067215, D := 65691648, P := 172379565773, Q := 164092642560, lo := 1462199754, hi := 2924399505, k := 14744245565, N0 := 464791870328130335207941332105050237635, pe := [(5, 1), (7, 1), (23, 1), (131, 1), (557, 1), (94224041, 1), (83979720725351871653081, 1)], hprime := hprime_1012, heq := rfl },
  { C := 125067215, D := 65691648, P := 127074044663, Q := 120965208000, lo := 1462945, hi := 2925886, k := 10863578544455, N0 := 252581164838031276834360407519720015545, pe := [(5, 1), (7, 1), (13, 1), (1061, 1), (76445801, 1), (6844166176091855695754459, 1)], hprime := hprime_1013, heq := rfl },
  { C := 125067215, D := 65691648, P := 7867133069, Q := 7488936000, lo := 1463649, hi := 2927294, k := 672238823165, N0 := 968100060175300477435351803654936835, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (68635239998248881774927458607227, 1)], hprime := hprime_1014, heq := rfl },
  { C := 125067215, D := 65691648, P := 86978608147, Q := 82797281280, lo := 1464309, hi := 2928616, k := 7428883898275, N0 := 118334713086169178288347168802250924125, pe := [(5, 3), (7, 3), (229, 1), (671591, 1), (6408598577, 1), (2800300321114717, 1)], hprime := hprime_1015, heq := rfl },
  { C := 125067215, D := 65691648, P := 15029353231, Q := 14306846400, lo := 1464445, hi := 2928887, k := 1283545312735, N0 := 3533196878433961520756367810930463265, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (258180261485857619346464582457469, 1)], hprime := hprime_1016, heq := rfl },
  { C := 125067215, D := 65691648, P := 66508453933, Q := 63311189760, lo := 1465218, hi := 2930434, k := 5676994142365, N0 := 69189622180102162563411889487553748835, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (3708904968110542083270538166044157, 1)], hprime := hprime_1017, heq := rfl },
  { C := 125067215, D := 65691648, P := 1499550359, Q := 1427462400, lo := 1466618, hi := 2933233, k := 127875690215, N0 := 35172996152550254946674319869333785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (30937, 1), (131512238364491500868485709, 1)], hprime := hprime_1018, heq := rfl },
  { C := 125067215, D := 65691648, P := 50969111009, Q := 48518870400, lo := 1466623, hi := 2933243, k := 4346427368465, N0 := 40635103648761071561657755136346135535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (2196619, 1), (472433513, 1), (5062273678814174723, 1)], hprime := hprime_1019, heq := rfl },
  { C := 125067215, D := 65691648, P := 185121397927, Q := 176222047680, lo := 1467546, hi := 2935089, k := 15776430889975, N0 := 536044070499875931497579095778077500425, pe := [(5, 2), (7, 1), (23, 2), (12401, 1), (466928161669535053783745581639, 1)], hprime := hprime_1020, heq := rfl },
  { C := 125067215, D := 65691648, P := 31769713091, Q := 30242446080, lo := 1467562, hi := 2935121, k := 2707452268115, N0 := 15787517305921490058193372016460231085, pe := [(5, 1), (7, 1), (23, 1), (19611822740275142929432760268894697, 1)], hprime := hprime_1021, heq := rfl },
  { C := 125067215, D := 65691648, P := 127053502187, Q := 120945652800, lo := 1467621, hi := 2935239, k := 10827211129595, N0 := 252499507595074203250972128798563974405, pe := [(5, 1), (7, 1), (43, 1), (18122881876004219, 1), (9257565123873999199, 1)], hprime := hprime_1022, heq := rfl },
  { C := 125067215, D := 65691648, P := 64976456297, Q := 61852801920, lo := 14683222, hi := 29366441, k := 553449725465, N0 := 66038778508135951061678257916649628135, pe := [(5, 1), (7, 1), (13, 1), (18077, 1), (8028996655714650583453840368661, 1)], hprime := hprime_1023, heq := rfl },
  { C := 125067215, D := 65691648, P := 173562711547, Q := 165218921280, lo := 14683770, hi := 29367537, k := 1478299307275, N0 := 471194096467702263242369154924631995125, pe := [(5, 3), (7, 1), (23, 1), (827, 1), (28311210705022404604977605499163, 1)], hprime := hprime_1024, heq := rfl },
  { C := 125067215, D := 65691648, P := 7237360057, Q := 6889438080, lo := 1468798, hi := 2937594, k := 616257080425, N0 := 819308786259806972169710243090477975, pe := [(5, 2), (7, 1), (157, 1), (5147, 1), (30971, 1), (187068435742340726576213, 1)], hprime := hprime_1025, heq := rfl },
  { C := 125067215, D := 65691648, P := 34013715907, Q := 32378572800, lo := 1469965, hi := 2939927, k := 2893950259795, N0 := 18096534439091682522238707705172684205, pe := [(5, 1), (7, 1), (313, 1), (43742223013, 1), (37764364547124563449627, 1)], hprime := hprime_1026, heq := rfl },
  { C := 125067215, D := 65691648, P := 31426816643, Q := 29916015360, lo := 14702793, hi := 29405583, k := 267327767315, N0 := 15448551716526569561861301589514779885, pe := [(5, 1), (7, 1), (23, 1), (21503, 1), (892468375293961267970484060119, 1)], hprime := hprime_1027, heq := rfl },
  { C := 125067215, D := 65691648, P := 185094120791, Q := 176196081600, lo := 1470475, hi := 2940947, k := 15742688986535, N0 := 535886112130315286270157777612284197465, pe := [(5, 1), (7, 1), (23, 1), (443, 1), (8521, 1), (10303, 1), (103857329, 1), (164809211349718633, 1)], hprime := hprime_1028, heq := rfl },
  { C := 125067215, D := 65691648, P := 127036383457, Q := 120929356800, lo := 1471542, hi := 2943082, k := 10796904950545, N0 := 252431469977214480603454731994811913455, pe := [(5, 1), (7, 1), (29, 1), (1054903, 1), (2065803164473, 1), (114123738062617463, 1)], hprime := hprime_1029, heq := rfl },
  { C := 125067215, D := 65691648, P := 7866444811, Q := 7488280800, lo := 1471894, hi := 2943785, k := 668414545435, N0 := 967930674954070732123675062291886565, pe := [(5, 1), (7, 1), (13, 1), (73, 1), (4167072830957, 1), (6993247610926524263, 1)], hprime := hprime_1030, heq := rfl },
  { C := 125067215, D := 65691648, P := 15028077557, Q := 14305632000, lo := 1472212, hi := 2944421, k := 1276665078245, N0 := 3532597103888811434017659897750281755, pe := [(5, 1), (19, 1), (23, 1), (20443, 1), (108272859337, 1), (730429714849941553, 1)], hprime := hprime_1031, heq := rfl },
  { C := 125067215, D := 65691648, P := 12914479003, Q := 12293640576, lo := 1472853, hi := 2945704, k := 1096633031851, N0 := 2608801491235961507827043828854154069, pe := [(7, 1), (17, 1), (23, 1), (31, 1), (2179405301, 1), (108633851093, 1), (129867764339, 1)], hprime := hprime_1032, heq := rfl },
  { C := 125067215, D := 65691648, P := 185070253297, Q := 176173361280, lo := 1473048, hi := 2946093, k := 15713164821025, N0 := 535747917651002416138144902223923281375, pe := [(5, 3), (7, 1), (23, 1), (26621014541664716329845709427275691, 1)], hprime := hprime_1033, heq := rfl },
  { C := 125067215, D := 65691648, P := 185063434013, Q := 176166869760, lo := 1473785, hi := 2947567, k := 15704729345165, N0 := 535708436787322058004766499771255858035, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (251, 1), (1151, 1), (2408729, 1), (16864514231, 1), (961102642607, 1)], hprime := hprime_1034, heq := rfl },
  { C := 125067215, D := 65691648, P := 127026112219, Q := 120919579200, lo := 1473906, hi := 2947808, k := 10778721243115, N0 := 252390651807053340253623349387707428885, pe := [(5, 1), (7, 1), (47, 1), (549845353, 1), (279040218902899799391658721, 1)], hprime := hprime_1035, heq := rfl },
  { C := 125067215, D := 65691648, P := 66498055759, Q := 63301291200, lo := 1474018, hi := 2948034, k := 5642218954015, N0 := 69167988874268882881865940254626357985, pe := [(5, 1), (7, 1), (337, 1), (359, 1), (16334759871639317184318916177037, 1)], hprime := hprime_1036, heq := rfl },
  { C := 125067215, D := 65691648, P := 127022688473, Q := 120916320000, lo := 1474695, hi := 2949387, k := 10772660007305, N0 := 252377046483758742343459397764530392695, pe := [(5, 1), (7, 1), (6709, 1), (270587, 1), (1434956249, 1), (2768078676588134531, 1)], hprime := hprime_1037, heq := rfl },
  { C := 125067215, D := 65691648, P := 15162422339, Q := 14433518400, lo := 1474962, hi := 2949922, k := 1285676130515, N0 := 3596039317672549171913663273771933485, pe := [(5, 1), (7, 1), (787, 1), (15227, 1), (1180365924757, 1), (7263578649683347, 1)], hprime := hprime_1038, heq := rfl },
  { C := 125067215, D := 65691648, P := 185042976161, Q := 176147395200, lo := 1476000, hi := 2951998, k := 15679422917585, N0 := 535590002924990786778108219502034490415, pe := [(5, 1), (7, 1), (23, 2), (661, 1), (43763020205230071604706019488801, 1)], hprime := hprime_1039, heq := rfl },
  { C := 125067215, D := 65691648, P := 127015840981, Q := 120909801600, lo := 1476277, hi := 2952551, k := 10760537535685, N0 := 252349836937308219832801258386963008315, pe := [(5, 1), (7, 1), (197, 1), (184909837264319, 1), (197928686021424949963, 1)], hprime := hprime_1040, heq := rfl },
  { C := 125067215, D := 65691648, P := 185029337593, Q := 176134412160, lo := 1477481, hi := 2954960, k := 15662551965865, N0 := 535511054290694775271566805229870997335, pe := [(5, 1), (7, 1), (23, 1), (43, 1), (15470491240522743760553713859016929, 1)], hprime := hprime_1041, heq := rfl },
  { C := 125067215, D := 65691648, P := 14665605413, Q := 13960584960, lo := 1478183, hi := 2956363, k := 1240839993365, N0 := 3364242118660379627133261936163833835, pe := [(5, 1), (7, 1), (17, 1), (1117, 1), (5061941302348547094382856144029, 1)], hprime := hprime_1042, heq := rfl },
  { C := 125067215, D := 65691648, P := 185022518309, Q := 176127920640, lo := 1478223, hi := 2956443, k := 15654116490005, N0 := 535471582155724220311665329865984476395, pe := [(5, 1), (7, 1), (17, 2), (19, 1), (23, 1), (6131, 1), (6521, 1), (7639, 1), (1023391249, 1), (387583587289, 1)], hprime := hprime_1043, heq := rfl },
  { C := 125067215, D := 65691648, P := 7129182377, Q := 6786460800, lo := 1478751, hi := 2957498, k := 602960326745, N0 := 794999218207150702610859798269497255, pe := [(5, 1), (7, 1), (79, 1), (8923, 1), (133727159, 1), (240957836281463401231, 1)], hprime := hprime_1044, heq := rfl },
  { C := 125067215, D := 65691648, P := 127002145997, Q := 120896764800, lo := 1479451, hi := 2958899, k := 10736292592445, N0 := 252295422244961868050164035106974991555, pe := [(5, 1), (7, 1), (17, 1), (47, 1), (743, 1), (12142433485279107442761634850089, 1)], hprime := hprime_1045, heq := rfl },
  { C := 125067215, D := 65691648, P := 185002060457, Q := 176108446080, lo := 1480453, hi := 2960903, k := 15628810062425, N0 := 535353174479522358605437830863105815975, pe := [(5, 2), (7, 1), (23, 1), (8914379269, 1), (14920500447319343772324371, 1)], hprime := hprime_1046, heq := rfl },
  { C := 125067215, D := 65691648, P := 50958628211, Q := 48508891200, lo := 1481950, hi := 2963897, k := 4300591192835, N0 := 40618390268055630157895611639148455165, pe := [(5, 1), (7, 1), (5119, 1), (119896426631599, 1), (1890877066258733999, 1)], hprime := hprime_1047, heq := rfl },
  { C := 125067215, D := 65691648, P := 184978192963, Q := 176085725760, lo := 1483063, hi := 2966124, k := 15599285896915, N0 := 535215048738799188464555756298894506285, pe := [(5, 1), (7, 1), (23, 1), (19813, 1), (244169155333, 1), (137433116644928346353, 1)], hprime := hprime_1048, heq := rfl },
  { C := 125067215, D := 65691648, P := 184971373679, Q := 176079234240, lo := 1483811, hi := 2967619, k := 15590850421055, N0 := 535175587514715887471500439795984113345, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (2437, 1), (28871, 1), (14596279, 1), (49796354479489941101, 1)], hprime := hprime_1049, heq := rfl },
  { C := 125067215, D := 65691648, P := 184967964037, Q := 176075988480, lo := 1484185, hi := 2968368, k := 15586632683125, N0 := 535155857448218599673315089487577723275, pe := [(5, 2), (7, 1), (23, 1), (5209, 1), (25524664428060778689216351035419, 1)], hprime := hprime_1050, heq := rfl },
  { C := 125067215, D := 65691648, P := 126981603521, Q := 120877209600, lo := 1484239, hi := 2968476, k := 10699925177585, N0 := 252213811207829073472905838874859846415, pe := [(5, 1), (7, 1), (19, 1), (379268889034329433793843366729112551, 1)], hprime := hprime_1051, heq := rfl },
  { C := 125067215, D := 65691648, P := 15025526209, Q := 14303203200, lo := 1488000, hi := 2975998, k := 1262904609265, N0 := 3531397707532728984391460345715422735, pe := [(5, 1), (13, 1), (23, 1), (149, 1), (1597, 1), (15956049154387, 1), (622141093228723, 1)], hprime := hprime_1052, heq := rfl },
  { C := 125067215, D := 65691648, P := 126964484791, Q := 120860913600, lo := 1488255, hi := 2976506, k := 10669618998535, N0 := 252145812094822916663830177478641865465, pe := [(5, 1), (7, 1), (21258649, 1), (338881650468573206757037607851, 1)], hprime := hprime_1053, heq := rfl },
  { C := 125067215, D := 65691648, P := 173545663337, Q := 165202692480, lo := 14894810, hi := 29789617, k := 1457210617625, N0 := 471101534410303537751599047807279468775, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (6884932910636514983582010198133423, 1)], hprime := hprime_1054, heq := rfl },
  { C := 125067215, D := 65691648, P := 184910000123, Q := 176020810560, lo := 1490577, hi := 2981151, k := 15514931138315, N0 := 534820501963289702335079544435647344885, pe := [(5, 1), (7, 1), (23, 1), (1689703, 1), (4269049, 1), (92102337426284234868031, 1)], hprime := hprime_1055, heq := rfl },
  { C := 125067215, D := 65691648, P := 126954213553, Q := 120851136000, lo := 1490675, hi := 2981347, k := 10651435291105, N0 := 252105017027573915817063836116057828895, pe := [(5, 1), (7, 1), (31, 1), (113, 1), (383937347293723, 1), (5355659364947353313, 1)], hprime := hprime_1056, heq := rfl },
  { C := 125067215, D := 65691648, P := 184906590481, Q := 176017564800, lo := 1490955, hi := 2981907, k := 15510713400385, N0 := 534800778443324766917001889443826631615, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (39079340770429285123639158892497379, 1)], hprime := hprime_1057, heq := rfl },
  { C := 125067215, D := 65691648, P := 10474968599, Q := 9971404800, lo := 1491291, hi := 2982579, k := 878484839015, N0 := 1716298049238843298920073464603288985, pe := [(5, 1), (7, 1), (293, 1), (165330029, 1), (1012290828822748257413843, 1)], hprime := hprime_1058, heq := rfl },
  { C := 125067215, D := 65691648, P := 12911580889, Q := 12290881680, lo := 1491293, hi := 2982584, k := 1082829963145, N0 := 2607630728225746832499845881831489655, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (2224858266196669, 1), (85644393604493527, 1)], hprime := hprime_1059, heq := rfl },
  { C := 125067215, D := 65691648, P := 126950789807, Q := 120847876800, lo := 1491483, hi := 2982964, k := 10645374055295, N0 := 252091419405250031074588231574387608705, pe := [(5, 1), (7, 1), (2473, 1), (8287, 1), (48607033, 1), (1746855511, 1), (4139162410451, 1)], hprime := hprime_1060, heq := rfl },
  { C := 125067215, D := 65691648, P := 184899771197, Q := 176011073280, lo := 1491711, hi := 2983420, k := 15502277924525, N0 := 534761332494483621477531195346282817875, pe := [(5, 3), (7, 1), (23, 1), (142799, 1), (29444179, 1), (140282977, 1), (45049971302939, 1)], hprime := hprime_1061, heq := rfl },
  { C := 125067215, D := 65691648, P := 184869084419, Q := 175981861440, lo := 1495125, hi := 2990246, k := 15464318283155, N0 := 534583843727662436045209234027946267245, pe := [(5, 1), (7, 1), (23, 1), (283, 1), (307, 1), (7643550476841457320614514191689, 1)], hprime := hprime_1062, heq := rfl },
  { C := 125067215, D := 65691648, P := 86916599911, Q := 82738252800, lo := 1495243, hi := 2990483, k := 7270007210935, N0 := 118166046698093639894744926968905301065, pe := [(5, 1), (7, 1), (83, 1), (683, 1), (1124717486239, 1), (52952006155356494029, 1)], hprime := hprime_1063, heq := rfl },
  { C := 125067215, D := 65691648, P := 126933671077, Q := 120831580800, lo := 1495540, hi := 2991077, k := 10615067876245, N0 := 252023436794323973910559028209969947755, pe := [(5, 1), (7, 1), (37, 1), (3923, 1), (18757, 1), (2364353, 1), (1118606032513313561083, 1)], hprime := hprime_1064, heq := rfl },
  { C := 125067215, D := 65691648, P := 42900452377, Q := 40838071680, lo := 14963392, hi := 29926782, k := 358571137225, N0 := 28787949401649086874657485957040613175, pe := [(5, 2), (7, 1), (12109, 1), (146018101741, 1), (93037429855026814769, 1)], hprime := hprime_1065, heq := rfl },
  { C := 125067215, D := 65691648, P := 86913155009, Q := 82734973440, lo := 1497001, hi := 2994000, k := 7261180728305, N0 := 118156679870182199457978149119824686095, pe := [(5, 1), (7, 1), (350940565929281, 1), (9619592224138462192357, 1)], hprime := hprime_1066, heq := rfl },
  { C := 125067215, D := 65691648, P := 24536497847, Q := 23356939200, lo := 14970069, hi := 29940136, k := 204989817095, N0 := 9416990602099242250880536117123718905, pe := [(5, 1), (7, 2), (17, 1), (239, 1), (359407, 1), (5199167, 1), (5062661977398311227, 1)], hprime := hprime_1067, heq := rfl },
  { C := 125067215, D := 65691648, P := 1714091551, Q := 1631689920, lo := 1497035, hi := 2994067, k := 143200975855, N0 := 45957381567615486363333461654012945, pe := [(5, 1), (7, 2), (17, 1), (23, 1), (1153, 1), (1429, 1), (63803, 1), (4563623409704419661, 1)], hprime := hprime_1068, heq := rfl },
  { C := 125067215, D := 65691648, P := 7864380037, Q := 7486315200, lo := 1497206, hi := 2994409, k := 656941712245, N0 := 967422608208452965684641693818223755, pe := [(5, 1), (7, 1), (13, 1), (107, 1), (563, 1), (576565687, 1), (61215848067151982683, 1)], hprime := hprime_1069, heq := rfl },
  { C := 125067215, D := 65691648, P := 12910614851, Q := 12289962048, lo := 1497545, hi := 2995087, k := 1078228940243, N0 := 2607240532280814654219681325190482477, pe := [(7, 1), (13, 1), (17, 2), (23, 1), (167, 1), (1273639, 1), (60237493, 1), (336421946208589, 1)], hprime := hprime_1070, heq := rfl },
  { C := 125067215, D := 65691648, P := 126923399839, Q := 120821803200, lo := 1497985, hi := 2995967, k := 10596884168815, N0 := 251982651628323032850820561666466103185, pe := [(5, 1), (7, 1), (4497817, 1), (1600666352641248174079753175923, 1)], hprime := hprime_1071, heq := rfl },
  { C := 125067215, D := 65691648, P := 184838397641, Q := 175952649600, lo := 1498555, hi := 2997107, k := 15426358641785, N0 := 534406384420236836323371901634245262215, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (51066066356448813791053215636334951, 1)], hprime := hprime_1072, heq := rfl },
  { C := 125067215, D := 65691648, P := 121510457413, Q := 115669008000, lo := 14986116, hi := 29972229, k := 1014070353205, N0 := 230948049425847777573371302902924206795, pe := [(5, 1), (7, 1), (13, 1), (919, 1), (35401, 1), (15601697763044288317215461971, 1)], hprime := hprime_1073, heq := rfl },
  { C := 125067215, D := 65691648, P := 184824759073, Q := 175939666560, lo := 1500085, hi := 3000167, k := 15409487690065, N0 := 534327523073038856551599758249890793135, pe := [(5, 1), (7, 1), (23, 1), (727, 1), (1042444414477, 1), (875839135870276596233, 1)], hprime := hprime_1074, heq := rfl },
  { C := 125067215, D := 65691648, P := 84353592823, Q := 80298408960, lo := 15004705, hi := 30009407, k := 703104134215, N0 := 111299741849746121884468564145647276985, pe := [(5, 1), (7, 1), (203911, 1), (94487938829587, 1), (165047550343604503, 1)], hprime := hprime_1075, heq := rfl },
  { C := 125067215, D := 65691648, P := 184804301221, Q := 175920192000, lo := 1502386, hi := 3004769, k := 15384181262485, N0 := 534209241963129140860787702034335217515, pe := [(5, 1), (7, 1), (23, 1), (167, 1), (7673, 1), (22619, 1), (22896043781020708208052787, 1)], hprime := hprime_1076, heq := rfl },
  { C := 125067215, D := 65691648, P := 126902857363, Q := 120802248000, lo := 1502900, hi := 3005797, k := 10560516753955, N0 := 251901091197569210518371503398538606045, pe := [(5, 1), (7, 1), (547, 1), (13157539367854228807436484899375221, 1)], hprime := hprime_1077, heq := rfl },
  { C := 125067215, D := 65691648, P := 66463395179, Q := 63268296000, lo := 1504152, hi := 3008302, k := 5526301659515, N0 := 69095902284268185766761038386648100485, pe := [(5, 1), (7, 1), (13, 1), (47, 1), (2027, 1), (13613, 1), (2767627, 1), (42308525099346811993, 1)], hprime := hprime_1078, heq := rfl },
  { C := 125067215, D := 65691648, P := 184766795159, Q := 175884488640, lo := 1506625, hi := 3013247, k := 15337786145255, N0 := 533992427267226603624302794089192261145, pe := [(5, 1), (7, 1), (23, 1), (663344630145623110092301607564213989, 1)], hprime := hprime_1079, heq := rfl },
  { C := 125067215, D := 65691648, P := 173532024769, Q := 165189709440, lo := 15068091, hi := 30136179, k := 1440339665905, N0 := 471027491310916909739090657429983124495, pe := [(5, 1), (7, 1), (23, 1), (20809417, 1), (28118390745817364621975711627, 1)], hprime := hprime_1080, heq := rfl },
  { C := 125067215, D := 65691648, P := 184763385517, Q := 175881242880, lo := 1507012, hi := 3014020, k := 15333568407325, N0 := 533972719022503823759809761502738127075, pe := [(5, 2), (7, 1), (19, 1), (23, 1), (59, 1), (118344361793763071738257159812443, 1)], hprime := hprime_1081, heq := rfl },
  { C := 125067215, D := 65691648, P := 121507033667, Q := 115665748800, lo := 15075804, hi := 30151605, k := 1008009117395, N0 := 230935034877020746955870548818198626605, pe := [(5, 1), (7, 1), (23, 1), (557, 1), (20410849169, 1), (25233510573387874177117, 1)], hprime := hprime_1082, heq := rfl },
  { C := 125067215, D := 65691648, P := 10472144929, Q := 9968716800, lo := 1507633, hi := 3015263, k := 868728170065, N0 := 1715372858603224091122053603148437935, pe := [(5, 1), (7, 1), (2158164779, 1), (1105400407697, 1), (20544059717407, 1)], hprime := hprime_1083, heq := rfl },
  { C := 125067215, D := 65691648, P := 31758997577, Q := 30232245120, lo := 1509583, hi := 3019164, k := 2631198377465, N0 := 15776868951233445409176284905386736135, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (1136128551445997, 1), (1014725425399958743, 1)], hprime := hprime_1084, heq := rfl },
  { C := 125067215, D := 65691648, P := 43533228337, Q := 41440452480, lo := 1509665, hi := 3019327, k := 3606486102625, N0 := 29643466962170266895833298801248783775, pe := [(5, 2), (7, 1), (169391239783830096547618850292850193, 1)], hprime := hprime_1085, heq := rfl },
  { C := 125067215, D := 65691648, P := 184732698739, Q := 175852031040, lo := 1510501, hi := 3020998, k := 15295608765955, N0 := 533795361186329685929641706516115112445, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (3352277, 1), (11988853, 1), (26032057, 1), (37282409689241, 1)], hprime := hprime_1086, heq := rfl },
  { C := 125067215, D := 65691648, P := 9275074243, Q := 8829192960, lo := 1511187, hi := 3022370, k := 767614552915, N0 := 1345618764915518958541763121927386285, pe := [(5, 1), (7, 1), (29933217403, 1), (1284400868391263610860317, 1)], hprime := hprime_1087, heq := rfl },
  { C := 125067215, D := 65691648, P := 7757700047, Q := 7384759200, lo := 15117704, hi := 30235405, k := 64178664095, N0 := 941353959982392362748167157954071905, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (41134813732879, 1), (422654075200120591, 1)], hprime := hprime_1088, heq := rfl },
  { C := 125067215, D := 65691648, P := 1294864091, Q := 1232616000, lo := 1511847, hi := 3023691, k := 107117459435, N0 := 26226215162540815625439645238380565, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (197, 1), (31025244472949, 1), (113412374441063, 1)], hprime := hprime_1089, heq := rfl },
  { C := 125067215, D := 65691648, P := 184712240887, Q := 175832556480, lo := 1512836, hi := 3025670, k := 15270302338375, N0 := 533677138995211141659798908149830628025, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (2501709312060054572412042227351837, 1)], hprime := hprime_1090, heq := rfl },
  { C := 125067215, D := 65691648, P := 86882150891, Q := 82705459200, lo := 1513020, hi := 3026037, k := 7181742384635, N0 := 118072395125734396193340369675439823365, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (2371, 1), (52567, 1), (2637150233, 1), (3889209345476621, 1)], hprime := hprime_1091, heq := rfl },
  { C := 125067215, D := 65691648, P := 184705421603, Q := 175826064960, lo := 1513617, hi := 3027230, k := 15261866862515, N0 := 533637734507741561294343617723996100685, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (5857, 1), (31249, 1), (278609519340991623023598013, 1)], hprime := hprime_1092, heq := rfl },
  { C := 125067215, D := 65691648, P := 126851501173, Q := 120753360000, lo := 1515338, hi := 3030673, k := 10469598216805, N0 := 251697247877965003444911460840020983195, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (149, 1), (1290986513, 1), (151358040154027714749043, 1)], hprime := hprime_1093, heq := rfl },
  { C := 125067215, D := 65691648, P := 10244974589, Q := 9752467200, lo := 1515850, hi := 3031698, k := 845275891565, N0 := 1641757525668267543439408568343820435, pe := [(5, 1), (7, 1), (4241, 1), (90469, 1), (163715413201, 1), (746763943577629, 1)], hprime := hprime_1094, heq := rfl },
  { C := 125067215, D := 65691648, P := 126848077427, Q := 120750100800, lo := 1516175, hi := 3032347, k := 10463536980995, N0 := 251683661257027851799133494986217643005, pe := [(5, 1), (7, 1), (31, 1), (2912227, 1), (15349721, 1), (19327967, 1), (268480902694877, 1)], hprime := hprime_1095, heq := rfl },
  { C := 125067215, D := 65691648, P := 12907716737, Q := 12287203152, lo := 1516624, hi := 3033245, k := 1064425871537, N0 := 2606070119621436259865891932367103823, pe := [(7, 1), (17, 1), (23, 1), (281, 1), (3181, 1), (6359, 1), (10597, 1), (34513, 1), (1117549, 1), (409845589, 1)], hprime := hprime_1096, heq := rfl },
  { C := 125067215, D := 65691648, P := 33618807433, Q := 32002629120, lo := 15168994, hi := 30337985, k := 277184570425, N0 := 17678751608284283303361733056325163975, pe := [(5, 2), (7, 1), (2729, 1), (5701, 1), (6493202819047610466544952653, 1)], hprime := hprime_1097, heq := rfl },
  { C := 125067215, D := 65691648, P := 7338591517, Q := 6985802880, lo := 1518242, hi := 3036481, k := 604526877325, N0 := 842388973066695876373447976291657075, pe := [(5, 2), (7, 1), (23, 2), (21447719, 1), (424265620963519468855819, 1)], hprime := hprime_1098, heq := rfl },
  { C := 125067215, D := 65691648, P := 126837806189, Q := 120740323200, lo := 1518691, hi := 3037380, k := 10445353273565, N0 := 251642903594493743481139125162380998435, pe := [(5, 1), (7, 1), (29, 1), (4931, 1), (6301, 1), (47779, 1), (508693, 1), (328307909660766797, 1)], hprime := hprime_1099, heq := rfl },
  { C := 125067215, D := 65691648, P := 50934168349, Q := 48485606400, lo := 1519015, hi := 3038026, k := 4193640116365, N0 := 40579405749148755622381740836397387635, pe := [(5, 1), (7, 1), (56599, 1), (20484665680185543723580043482039, 1)], hprime := hprime_1100, heq := rfl },
  { C := 125067215, D := 65691648, P := 14209111823, Q := 13526036160, lo := 1519938, hi := 3039873, k := 1169189800415, N0 := 3158065316585631221306987622745994785, pe := [(5, 1), (7, 5), (13, 1), (19, 1), (31130454840977, 1), (4887406749576829, 1)], hprime := hprime_1101, heq := rfl },
  { C := 125067215, D := 65691648, P := 15020423513, Q := 14298345600, lo := 1520632, hi := 3041262, k := 1235383671305, N0 := 3528999525757434980543926338947720695, pe := [(5, 1), (7, 1), (23, 1), (311, 1), (2490119, 1), (575636909, 1), (9833918304937079, 1)], hprime := hprime_1102, heq := rfl },
  { C := 125067215, D := 65691648, P := 20515249991, Q := 19529018880, lo := 1521190, hi := 3042377, k := 1686697483415, N0 := 6583257924811378484487127488412967785, pe := [(5, 1), (7, 1), (71, 2), (430487, 1), (596917603, 1), (145205043567698551, 1)], hprime := hprime_1103, heq := rfl },
  { C := 125067215, D := 65691648, P := 184633819121, Q := 175757904000, lo := 1521862, hi := 3043721, k := 15173294365985, N0 := 533224075221953361890174647083591394015, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (12163, 1), (3050239, 1), (939692351590485808368181, 1)], hprime := hprime_1104, heq := rfl },
  { C := 125067215, D := 65691648, P := 18531469501, Q := 17640604800, lo := 1523077, hi := 3046151, k := 1521709911085, N0 := 5371640773387682153384968194133160915, pe := [(5, 1), (7, 1), (13, 1), (1549, 1), (63884911859, 1), (119301484382628934643, 1)], hprime := hprime_1105, heq := rfl },
  { C := 125067215, D := 65691648, P := 184620180553, Q := 175744920960, lo := 1523443, hi := 3046884, k := 15156423414265, N0 := 533145301161853413853171774587045948935, pe := [(5, 1), (7, 1), (23, 1), (662292299579942129010151272778939067, 1)], hprime := hprime_1106, heq := rfl },
  { C := 125067215, D := 65691648, P := 184613361269, Q := 175738429440, lo := 1524236, hi := 3048468, k := 15147987938405, N0 := 533105916313980890628039570110968451995, pe := [(5, 1), (7, 1), (23, 1), (1303, 1), (33055019, 1), (15375731803678665932813387, 1)], hprime := hprime_1107, heq := rfl },
  { C := 125067215, D := 65691648, P := 184609951627, Q := 175735183680, lo := 1524632, hi := 3049261, k := 15143770200475, N0 := 533086224435588991713815775815978509925, pe := [(5, 2), (7, 1), (23, 1), (47, 1), (2817952818478070525776745213775491, 1)], hprime := hprime_1108, heq := rfl },
  { C := 125067215, D := 65691648, P := 43526197493, Q := 41433759360, lo := 1524677, hi := 3049352, k := 3570398158565, N0 := 29633892392283212002278611645579108635, pe := [(5, 1), (7, 1), (4637783, 1), (182561935256462051571245581567, 1)], hprime := hprime_1109, heq := rfl },
  { C := 125067215, D := 65691648, P := 126810416221, Q := 120714249600, lo := 1525445, hi := 3050887, k := 10396863387085, N0 := 251534232629769996508310675707688036915, pe := [(5, 1), (7, 1), (653286358223141, 1), (11000830294998805188509, 1)], hprime := hprime_1110, heq := rfl },
  { C := 125067215, D := 65691648, P := 172481855033, Q := 164190015360, lo := 152692367, hi := 305384732, k := 141276383465, N0 := 465343647535172506076752630117531219735, pe := [(5, 1), (7, 1), (23, 1), (79, 1), (983, 1), (7443844636038417802329076654211, 1)], hprime := hprime_1111, heq := rfl },
  { C := 125067215, D := 65691648, P := 6682963981, Q := 6361689600, lo := 15272269, hi := 30544534, k := 54727938685, N0 := 698594605031184931857747134966525315, pe := [(5, 1), (7, 1), (23, 1), (157, 1), (99523, 1), (19440177103, 1), (2856972228065951, 1)], hprime := hprime_1112, heq := rfl },
  { C := 125067215, D := 65691648, P := 184582674491, Q := 175709217600, lo := 1527811, hi := 3055619, k := 15110028297035, N0 := 532928702501518505160240812089230326965, pe := [(5, 1), (7, 1), (23, 1), (8824237, 1), (160028120589119, 1), (468813125391371, 1)], hprime := hprime_1113, heq := rfl },
  { C := 125067215, D := 65691648, P := 126800144983, Q := 120704472000, lo := 1527994, hi := 3055984, k := 10378679679655, N0 := 251493487068761294596683708440504960345, pe := [(5, 1), (7, 1), (8017, 1), (1209390279659, 1), (741106019855721315689, 1)], hprime := hprime_1114, heq := rfl },
  { C := 125067215, D := 65691648, P := 28132559467, Q := 26780140800, lo := 1528246, hi := 3056490, k := 2302288502395, N0 := 12379574947504993551320599752465801605, pe := [(5, 1), (7, 1), (17, 1), (863, 1), (146183159, 1), (164922773347626432223727, 1)], hprime := hprime_1115, heq := rfl },
  { C := 125067215, D := 65691648, P := 86851146773, Q := 82675944960, lo := 1529397, hi := 3058791, k := 7102304040965, N0 := 117988140453445882127976388386268170235, pe := [(5, 1), (7, 1), (17, 1), (14231501, 1), (13933835631257526020630458013, 1)], hprime := hprime_1116, heq := rfl },
  { C := 125067215, D := 65691648, P := 184569035923, Q := 175696234560, lo := 1529406, hi := 3058808, k := 15093157345315, N0 := 532849950263193065056930257314637137885, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (37, 1), (4767379, 1), (197503158391467308007498461, 1)], hprime := hprime_1117, heq := rfl },
  { C := 125067215, D := 65691648, P := 64969524181, Q := 61846202880, lo := 15323544, hi := 30647084, k := 530266266565, N0 := 66024688168842036043918633702259352635, pe := [(5, 1), (7, 1), (2957, 1), (238879, 1), (1263741901, 1), (2113248805664138687, 1)], hprime := hprime_1118, heq := rfl },
  { C := 125067215, D := 65691648, P := 66432200657, Q := 63238600320, lo := 1532375, hi := 3064746, k := 5421976094465, N0 := 69031056487381790761614725500424059135, pe := [(5, 1), (7, 1), (37, 1), (45403, 1), (1174059756522506094695573166851, 1)], hprime := hprime_1119, heq := rfl },
  { C := 125067215, D := 65691648, P := 184541758787, Q := 175670268480, lo := 1532606, hi := 3065208, k := 15059415441875, N0 := 532692463243961791197263001943012564525, pe := [(5, 2), (7, 1), (23, 1), (17758767007, 1), (7452429188851753707206603, 1)], hprime := hprime_1120, heq := rfl },
  { C := 125067215, D := 65691648, P := 86840812067, Q := 82666106880, lo := 1534938, hi := 3069872, k := 7075824593075, N0 := 117960062245385108372693683102147221325, pe := [(5, 2), (7, 1), (23, 1), (311, 1), (47017, 1), (4191581, 1), (92347267, 1), (5177878964477, 1)], hprime := hprime_1121, heq := rfl },
  { C := 125067215, D := 65691648, P := 184517891293, Q := 175647548160, lo := 1535418, hi := 3070832, k := 15029891276365, N0 := 532554681196187121012034931499549286835, pe := [(5, 1), (7, 1), (23, 1), (479, 1), (41420873671, 1), (33343682176124149087183, 1)], hprime := hprime_1122, heq := rfl },
  { C := 125067215, D := 65691648, P := 50923685551, Q := 48475627200, lo := 1535485, hi := 3070967, k := 4147803940735, N0 := 40562703827934018852846280788379867265, pe := [(5, 1), (7, 3), (13, 1), (19, 1), (29, 1), (410807, 1), (622201692919, 1), (12918104616049, 1)], hprime := hprime_1123, heq := rfl },
  { C := 125067215, D := 65691648, P := 24161581793, Q := 23000060160, lo := 1536125, hi := 3072247, k := 1967173870865, N0 := 9131412602068167573864216264344132335, pe := [(5, 1), (7, 1), (43, 1), (971, 1), (229242062727347, 1), (27257619788371391, 1)], hprime := hprime_1124, heq := rfl },
  { C := 125067215, D := 65691648, P := 12904818623, Q := 12284444256, lo := 1536204, hi := 3072406, k := 1050622802831, N0 := 2604899969725185076242158955193189489, pe := [(7, 1), (17, 1), (23, 1), (548546129, 1), (1268026433, 1), (1368279410230321, 1)], hprime := hprime_1125, heq := rfl },
  { C := 125067215, D := 65691648, P := 126765907523, Q := 120671880000, lo := 1536555, hi := 3073106, k := 10318067321555, N0 := 251357692368403543267438701373606278445, pe := [(5, 1), (7, 1), (389, 1), (253522253, 1), (189860040301, 1), (383552555363531, 1)], hprime := hprime_1126, heq := rfl },
  { C := 125067215, D := 65691648, P := 17355714223, Q := 16521361920, lo := 15367083, hi := 30734163, k := 141251989375, N0 := 4711638559744019582157255588122833025, pe := [(5, 2), (7, 1), (578857, 1), (25174195246703, 1), (1847596083627193, 1)], hprime := hprime_1127, heq := rfl },
  { C := 125067215, D := 65691648, P := 184500843083, Q := 175631319360, lo := 1537433, hi := 3074863, k := 15008802586715, N0 := 532456276358663896275146754329480216485, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (85933, 1), (452771597124852102151693103957, 1)], hprime := hprime_1128, heq := rfl },
  { C := 125067215, D := 65691648, P := 126759060031, Q := 120665361600, lo := 1538279, hi := 3076555, k := 10305944849935, N0 := 251330537828886686240268755435373294065, pe := [(5, 1), (7, 1), (41, 1), (43, 1), (129607, 1), (758963, 1), (35404487023, 1), (1169546612251, 1)], hprime := hprime_1129, heq := rfl },
  { C := 125067215, D := 65691648, P := 184490614157, Q := 175621582080, lo := 1538645, hi := 3077287, k := 14996149372925, N0 := 532397237820504863019752311571829225475, pe := [(5, 2), (7, 1), (23, 1), (53, 1), (2495709540937559418819886612313743, 1)], hprime := hprime_1130, heq := rfl },
  { C := 125067215, D := 65691648, P := 66425268541, Q := 63232001280, lo := 1538794, hi := 3077586, k := 5398792635565, N0 := 69016650444509452180154481546111351635, pe := [(5, 1), (7, 1), (986191, 1), (1999515609465667174589752218271, 1)], hprime := hprime_1131, heq := rfl },
  { C := 125067215, D := 65691648, P := 184480385231, Q := 175611844800, lo := 1539859, hi := 3079715, k := 14983496159135, N0 := 532338202555612005954411716472471072865, pe := [(5, 1), (7, 1), (23, 1), (463, 1), (1428271474331894358838285865802211, 1)], hprime := hprime_1132, heq := rfl },
  { C := 125067215, D := 65691648, P := 86830477361, Q := 82656268800, lo := 1540520, hi := 3081037, k := 7049345145185, N0 := 117931987378675366750663622057494406815, pe := [(5, 1), (7, 1), (890707, 1), (1549677887, 1), (2441109560252541112201, 1)], hprime := hprime_1133, heq := rfl },
  { C := 125067215, D := 65691648, P := 184466746663, Q := 175598861760, lo := 1541481, hi := 3082959, k := 14966625207415, N0 := 532259493960835581718485797141782395785, pe := [(5, 1), (7, 1), (23, 1), (1962403, 1), (72792199673, 1), (4628651614774281823, 1)], hprime := hprime_1134, heq := rfl },
  { C := 125067215, D := 65691648, P := 66421802483, Q := 63228701760, lo := 1542025, hi := 3084047, k := 5387200906115, N0 := 69009447986829672931502396389919145085, pe := [(5, 1), (7, 2), (137, 1), (181, 1), (120919, 1), (1676497, 1), (1712673929, 1), (32716837187, 1)], hprime := hprime_1135, heq := rfl },
  { C := 125067215, D := 65691648, P := 184449698453, Q := 175582632960, lo := 1543513, hi := 3087023, k := 14945536517765, N0 := 532161116400530491898713017124153645435, pe := [(5, 1), (7, 1), (23, 1), (47, 1), (1597, 1), (8807334361160201873469690669413, 1)], hprime := hprime_1136, heq := rfl },
  { C := 125067215, D := 65691648, P := 184446288811, Q := 175579387200, lo := 1543920, hi := 3087838, k := 14941318779835, N0 := 532141441979558199331443077006725508165, pe := [(5, 1), (7, 1), (23, 1), (547, 1), (32797, 1), (62347, 1), (487421589419, 1), (1212521457919, 1)], hprime := hprime_1137, heq := rfl },
  { C := 125067215, D := 65691648, P := 184439469527, Q := 175572895680, lo := 1544735, hi := 3089468, k := 14932883303975, N0 := 532102094228702339593587812657966846425, pe := [(5, 2), (7, 1), (13, 1), (19, 1), (23, 1), (131, 1), (9907, 1), (78384330883, 1), (5261255783962261, 1)], hprime := hprime_1138, heq := rfl },
  { C := 125067215, D := 65691648, P := 184425830959, Q := 175559912640, lo := 1546368, hi := 3092733, k := 14916012352255, N0 := 532023403091345521704615747504839974145, pe := [(5, 1), (7, 1), (23, 1), (1307, 1), (4621, 1), (1031299, 1), (3998707, 1), (26535001760543659, 1)], hprime := hprime_1139, heq := rfl },
  { C := 125067215, D := 65691648, P := 126724822571, Q := 120632769600, lo := 1546962, hi := 3093920, k := 10245332491835, N0 := 251194787134075867297814303119942132165, pe := [(5, 1), (7, 1), (60719, 1), (216698039, 1), (545460098509576061548559, 1)], hprime := hprime_1140, heq := rfl },
  { C := 125067215, D := 65691648, P := 173501337991, Q := 165160497600, lo := 15473218, hi := 30946432, k := 1402380024535, N0 := 470860915613527141946296788859969799465, pe := [(5, 1), (7, 1), (23, 1), (1913, 1), (127031, 1), (2406977748867270635980676171, 1)], hprime := hprime_1141, heq := rfl },
  { C := 125067215, D := 65691648, P := 50067590381, Q := 47660659200, lo := 15479760, hi := 30959517, k := 404516264285, N0 := 39210318239650742267671816403391063715, pe := [(5, 1), (7, 3), (14731, 1), (447702132069671, 1), (3466688746293301, 1)], hprime := hprime_1142, heq := rfl },
  { C := 125067215, D := 65691648, P := 12902886547, Q := 12282604992, lo := 1549546, hi := 3099090, k := 1041420757027, N0 := 2604120015773866070898590534660282333, pe := [(7, 1), (17, 1), (23, 1), (169217, 1), (5622664974582755078353527277, 1)], hprime := hprime_1143, heq := rfl },
  { C := 125067215, D := 65691648, P := 126714551333, Q := 120622992000, lo := 1549586, hi := 3099170, k := 10227148784405, N0 := 251154069076533998127931432572426255595, pe := [(5, 1), (7, 1), (7175830545043828517940898073497893017, 1)], hprime := hprime_1144, heq := rfl },
  { C := 125067215, D := 65691648, P := 6736540691, Q := 6412694400, lo := 1550020, hi := 3100036, k := 543555196835, N0 := 709841053655261831317563657552259165, pe := [(5, 1), (7, 1), (23, 1), (2711, 1), (38113, 1), (335897, 1), (25407179467323241543, 1)], hprime := hprime_1145, heq := rfl },
  { C := 125067215, D := 65691648, P := 184395144181, Q := 175530700800, lo := 1550056, hi := 3100108, k := 14878052710885, N0 := 531846369308522826689778610689207961115, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (79, 1), (13309, 1), (1344359, 1), (1239827294316790003691, 1)], hprime := hprime_1146, heq := rfl },
  { C := 125067215, D := 65691648, P := 126707703841, Q := 120616473600, lo := 1551342, hi := 3102680, k := 10215026312785, N0 := 251126925538403874197459125322060151215, pe := [(5, 1), (7, 1), (117961013, 1), (60825647668717187383030678673, 1)], hprime := hprime_1147, heq := rfl },
  { C := 125067215, D := 65691648, P := 28943363167, Q := 27551966400, lo := 1551672, hi := 3103341, k := 2332882984495, N0 := 13103437028705732000399912571045847505, pe := [(5, 1), (7, 1), (374383915105878057154283216315595643, 1)], hprime := hprime_1148, heq := rfl },
  { C := 125067215, D := 65691648, P := 66411404309, Q := 63218803200, lo := 1551801, hi := 3103598, k := 5352425717765, N0 := 68987842868815895353858288205199114235, pe := [(5, 1), (7, 1), (8731, 1), (34549, 1), (6534390000075920767008449759, 1)], hprime := hprime_1149, heq := rfl },
  { C := 125067215, D := 65691648, P := 10464803387, Q := 9961728000, lo := 1551892, hi := 3103781, k := 843360830795, N0 := 1712968530304906831890701075830209205, pe := [(5, 1), (7, 1), (17, 1), (79, 1), (4721, 1), (67601, 1), (329309, 1), (346748512334846669, 1)], hprime := hprime_1150, heq := rfl },
  { C := 125067215, D := 65691648, P := 1263430171, Q := 1202693184, lo := 1552859, hi := 3105715, k := 101756710699, N0 := 24968343201973559335788003765506261, pe := [(7, 1), (23, 2), (631, 1), (10685790465850731957079390277, 1)], hprime := hprime_1151, heq := rfl },
  { C := 125067215, D := 65691648, P := 121489914937, Q := 115649452800, lo := 15540924, hi := 31081844, k := 977702938345, N0 := 230869967633578960416715597738504165655, pe := [(5, 1), (7, 1), (5569, 1), (73693, 1), (57447653, 1), (4919103067, 1), (56877137399, 1)], hprime := hprime_1152, heq := rfl },
  { C := 125067215, D := 65691648, P := 184357638119, Q := 175494997440, lo := 1554588, hi := 3109173, k := 14831657593655, N0 := 531630034691659463994524692627014636745, pe := [(5, 1), (7, 1), (23, 1), (119293, 1), (33581824273, 1), (164852061761155754281, 1)], hprime := hprime_1153, heq := rfl },
  { C := 125067215, D := 65691648, P := 184343999551, Q := 175482014400, lo := 1556243, hi := 3112484, k := 14814786641935, N0 := 531551378469141858799460335829011374065, pe := [(5, 1), (7, 1), (23, 1), (347, 1), (313373, 1), (17514442730051, 1), (346706508721393, 1)], hprime := hprime_1154, heq := rfl },
  { C := 125067215, D := 65691648, P := 12901920509, Q := 12281685360, lo := 1556306, hi := 3112609, k := 1036819734125, N0 := 2603730082592061103348482393668739475, pe := [(5, 2), (7, 1), (17, 1), (23, 1), (449, 1), (68258413, 1), (1241591203340035950791, 1)], hprime := hprime_1155, heq := rfl },
  { C := 125067215, D := 65691648, P := 184337180267, Q := 175475522880, lo := 1557072, hi := 3114142, k := 14806351166075, N0 := 531512052540060506995297389202204968325, pe := [(5, 2), (7, 1), (23, 2), (89, 1), (2643084713, 1), (24407219495414599050523, 1)], hprime := hprime_1156, heq := rfl },
  { C := 125067215, D := 65691648, P := 66404472193, Q := 63212204160, lo := 1558389, hi := 3116774, k := 5329242258865, N0 := 68973441335994677109022338818599584335, pe := [(5, 1), (7, 1), (233, 1), (581981, 1), (31773145133, 1), (457392371158055909, 1)], hprime := hprime_1157, heq := rfl },
  { C := 125067215, D := 65691648, P := 10463673919, Q := 9960652800, lo := 1558939, hi := 3117874, k := 839458163215, N0 := 1712598783304434007527351855276684785, pe := [(5, 1), (7, 1), (59, 1), (70183, 1), (11816902352058822130324544183, 1)], hprime := hprime_1158, heq := rfl },
  { C := 125067215, D := 65691648, P := 126676890127, Q := 120587140800, lo := 1559291, hi := 3118580, k := 10160475190495, N0 := 251004797769106426119884846530393033505, pe := [(5, 1), (7, 1), (7321, 1), (22123, 1), (138739553, 1), (319153242660055360457, 1)], hprime := hprime_1159, heq := rfl },
  { C := 125067215, D := 65691648, P := 184306493489, Q := 175446311040, lo := 1560815, hi := 3121626, k := 14768391524705, N0 := 531335103862158392921860291502186753695, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (50772585175552641464105140133988223, 1)], hprime := hprime_1160, heq := rfl },
  { C := 125067215, D := 65691648, P := 184303083847, Q := 175443065280, lo := 1561232, hi := 3122460, k := 14764173786775, N0 := 531315444716428255908174973790125195625, pe := [(5, 4), (7, 1), (23, 1), (5333, 1), (6359233, 1), (4684743821, 1), (33234134928457, 1)], hprime := hprime_1161, heq := rfl },
  { C := 125067215, D := 65691648, P := 86789138537, Q := 82616916480, lo := 1563275, hi := 3126547, k := 6943427353625, N0 := 117819721325346721595069820273564492775, pe := [(5, 2), (7, 1), (1149971, 1), (585454372702053090755306352563, 1)], hprime := hprime_1162, heq := rfl },
  { C := 125067215, D := 65691648, P := 15014045143, Q := 14292273600, lo := 1563525, hi := 3127048, k := 1200982498855, N0 := 3526002944044950404618630887929373145, pe := [(5, 1), (23, 1), (863, 1), (35528267862813747842396401712221, 1)], hprime := hprime_1163, heq := rfl },
  { C := 125067215, D := 65691648, P := 50906214221, Q := 48458995200, lo := 1563759, hi := 3127515, k := 4071410314685, N0 := 40534874932236593993104969674470773315, pe := [(5, 1), (7, 1), (1158139283778188399802999133556307809, 1)], hprime := hprime_1164, heq := rfl },
  { C := 125067215, D := 65691648, P := 8615885017, Q := 8201692800, lo := 1563940, hi := 3127877, k := 689007051145, N0 := 1161146519608950969148511866754612855, pe := [(5, 1), (7, 1), (89, 1), (4097871016311587, 1), (90964238719734871, 1)], hprime := hprime_1165, heq := rfl },
  { C := 125067215, D := 65691648, P := 184272397069, Q := 175413853440, lo := 1564995, hi := 3129988, k := 14726214145405, N0 := 531138528771187903735276352673035364995, pe := [(5, 1), (7, 1), (23, 1), (641, 1), (3593, 1), (714809, 1), (400780577939389609201927, 1)], hprime := hprime_1166, heq := rfl },
  { C := 125067215, D := 65691648, P := 184255348859, Q := 175397624640, lo := 1567095, hi := 3134187, k := 14705125455755, N0 := 531040254864311726600542081834679830645, pe := [(5, 1), (7, 1), (23, 1), (10663, 1), (61866016621510817472451273351303, 1)], hprime := hprime_1167, heq := rfl },
  { C := 125067215, D := 65691648, P := 86782248733, Q := 82610357760, lo := 1567135, hi := 3134267, k := 6925774388365, N0 := 117801015514115775165308299904304382835, pe := [(5, 1), (7, 1), (29, 1), (116060113807010615926412118132319589, 1)], hprime := hprime_1168, heq := rfl },
  { C := 125067215, D := 65691648, P := 184224662081, Q := 175368412800, lo := 1570889, hi := 3141775, k := 14667165814385, N0 := 530863384744797841088397327933689737615, pe := [(5, 1), (7, 1), (23, 1), (4309546548707, 1), (153022507901405360074049, 1)], hprime := hprime_1169, heq := rfl },
  { C := 125067215, D := 65691648, P := 126632381429, Q := 120544771200, lo := 1570926, hi := 3141850, k := 10081679124965, N0 := 250828443431175762213202966021261547035, pe := [(5, 1), (7, 1), (149, 1), (223, 1), (48989, 1), (5711401, 1), (770861542315418136767, 1)], hprime := hprime_1170, heq := rfl },
  { C := 125067215, D := 65691648, P := 15012769469, Q := 14291059200, lo := 1572401, hi := 3144798, k := 1194102264365, N0 := 3525403780436671213284788072051207635, pe := [(5, 1), (23, 1), (43, 1), (37307, 1), (19109628436383845823964909049, 1)], hprime := hprime_1171, heq := rfl },
  { C := 125067215, D := 65691648, P := 86771914027, Q := 82600519680, lo := 1572962, hi := 3145922, k := 6899294940475, N0 := 117772959581728548965043222883304329925, pe := [(5, 2), (7, 1), (26233955646325267, 1), (25653330726786123113, 1)], hprime := hprime_1172, heq := rfl },
  { C := 125067215, D := 65691648, P := 10461414983, Q := 9958502400, lo := 1573230, hi := 3146457, k := 831652828055, N0 := 1711859409032133761984602041089059945, pe := [(5, 1), (7, 3), (420401701, 1), (2374321391297689896189623, 1)], hprime := hprime_1173, heq := rfl },
  { C := 125067215, D := 65691648, P := 184190565661, Q := 175335955200, lo := 1575128, hi := 3150252, k := 14624988435085, N0 := 530666896940925383636582659992347372915, pe := [(5, 1), (7, 1), (23, 1), (37, 1), (89, 1), (1471, 1), (9462191, 1), (14382354959724834906611, 1)], hprime := hprime_1174, heq := rfl },
  { C := 125067215, D := 65691648, P := 6735566569, Q := 6411767040, lo := 1575558, hi := 3151112, k := 534667428505, N0 := 709635771205528382960857208849857895, pe := [(5, 1), (7, 1), (23, 1), (25127, 1), (28665897355603, 1), (1223864781888319, 1)], hprime := hprime_1175, heq := rfl },
  { C := 125067215, D := 65691648, P := 184183746377, Q := 175329463680, lo := 1575978, hi := 3151954, k := 14616552959225, N0 := 530627603744505793732958189948469351175, pe := [(5, 2), (7, 1), (23, 1), (3067, 1), (42984331604072670502298212787981, 1)], hprime := hprime_1176, heq := rfl },
  { C := 125067215, D := 65691648, P := 126611838953, Q := 120525216000, lo := 1576358, hi := 3152713, k := 10045311710105, N0 := 250747070023996402524613765447071009895, pe := [(5, 1), (7, 1), (43, 1), (69600110213, 1), (2393808692878107581256283, 1)], hprime := hprime_1177, heq := rfl },
  { C := 125067215, D := 65691648, P := 184159878883, Q := 175306743360, lo := 1578963, hi := 3157924, k := 14587028793715, N0 := 530490089013468845735461011598921209485, pe := [(5, 1), (7, 1), (23, 1), (59, 1), (167700229, 1), (7062339155303, 1), (9430770079769, 1)], hprime := hprime_1178, heq := rfl },
  { C := 125067215, D := 65691648, P := 43501589539, Q := 41410333440, lo := 1579700, hi := 3159396, k := 3444090354355, N0 := 29600393576359754796969572392353908045, pe := [(5, 1), (7, 1), (23, 1), (31, 1), (1186150814520527140732100676912599, 1)], hprime := hprime_1179, heq := rfl },
  { C := 125067215, D := 65691648, P := 126594720223, Q := 120508920000, lo := 1580914, hi := 3161825, k := 10015005531055, N0 := 250679268935951441456095600432456868945, pe := [(5, 1), (7, 1), (17, 1), (59, 1), (179, 1), (16599589, 1), (2403250691455900802073839, 1)], hprime := hprime_1180, heq := rfl },
  { C := 125067215, D := 65691648, P := 184142830673, Q := 175290514560, lo := 1581103, hi := 3162203, k := 14565940104065, N0 := 530391875116472565418380614495934379135, pe := [(5, 1), (7, 1), (23, 1), (67, 1), (60579037, 1), (162331878500307234837036133, 1)], hprime := hprime_1181, heq := rfl },
  { C := 125067215, D := 65691648, P := 50895731423, Q := 48449016000, lo := 1581239, hi := 3162474, k := 4025574139055, N0 := 40518182178614420930950856385797380945, pe := [(5, 1), (7, 1), (27485331770357, 1), (42119278662262822091311, 1)], hprime := hprime_1182, heq := rfl },
  { C := 125067215, D := 65691648, P := 184139421031, Q := 175287268800, lo := 1581532, hi := 3163061, k := 14561722366135, N0 := 530372233428162034751649150961434625865, pe := [(5, 1), (7, 1), (23, 1), (71, 1), (229, 1), (311, 1), (7039, 1), (1120623199, 1), (16518100524793937, 1)], hprime := hprime_1183, heq := rfl },
  { C := 125067215, D := 65691648, P := 66380209787, Q := 63189107520, lo := 1581905, hi := 3163807, k := 5248100152715, N0 := 68923047810004604135735289205748320885, pe := [(5, 1), (7, 1), (190283, 1), (10348953597687144806980773630517, 1)], hprime := hprime_1184, heq := rfl },
  { C := 125067215, D := 65691648, P := 184132601747, Q := 175280777280, lo := 1582390, hi := 3164777, k := 14553286890275, N0 := 530332951142629698814870839778532732125, pe := [(5, 3), (7, 1), (23, 1), (330150407, 1), (79818008168814971410140791, 1)], hprime := hprime_1185, heq := rfl },
  { C := 125067215, D := 65691648, P := 184118963179, Q := 175267794240, lo := 1584109, hi := 3168215, k := 14536415938555, N0 := 530254390935919928528052680957119395845, pe := [(5, 1), (7, 1), (23, 1), (233, 1), (1571, 1), (1799518381044564609592002354803, 1)], hprime := hprime_1186, heq := rfl },
  { C := 125067215, D := 65691648, P := 126581025239, Q := 120495883200, lo := 1584579, hi := 3169155, k := 9990760587815, N0 := 250625034666347512459299651633485684185, pe := [(5, 1), (7, 1), (104083651214857001, 1), (68797694859874689691, 1)], hprime := hprime_1187, heq := rfl },
  { C := 125067215, D := 65691648, P := 6540855173, Q := 6226416000, lo := 1584928, hi := 3169853, k := 516141682805, N0 := 669200564170030025096303604157837195, pe := [(5, 1), (7, 1), (1997, 1), (9574369613992846771533065371741, 1)], hprime := hprime_1188, heq := rfl },
  { C := 125067215, D := 65691648, P := 10406902613, Q := 9906610560, lo := 1585384, hi := 3170764, k := 820977072965, N0 := 1694065558535929915604121493181826235, pe := [(5, 1), (7, 1), (29, 2), (80687, 1), (1611079, 1), (442736948824866072697, 1)], hprime := hprime_1189, heq := rfl },
  { C := 125067215, D := 65691648, P := 42837174781, Q := 40777833600, lo := 158602226, hi := 317204449, k := 33779640685, N0 := 28703086610992544467456598027046983315, pe := [(5, 1), (7, 1), (3049, 1), (65581, 1), (1301857, 1), (44796613, 1), (70326116631721, 1)], hprime := hprime_1190, heq := rfl },
  { C := 125067215, D := 65691648, P := 126574177747, Q := 120489364800, lo := 1586418, hi := 3172834, k := 9978638116195, N0 := 250597919731822894580241204971573467805, pe := [(5, 1), (7, 1), (4253209, 1), (1683420815616248441254196570647, 1)], hprime := hprime_1191, heq := rfl },
  { C := 125067215, D := 65691648, P := 86747799713, Q := 82577564160, lo := 1586735, hi := 3173467, k := 6837509562065, N0 := 117707508733634590571518326321124729135, pe := [(5, 1), (7, 1), (13, 1), (683, 1), (378766942009668368611389076379659, 1)], hprime := hprime_1192, heq := rfl },
  { C := 125067215, D := 65691648, P := 50892237157, Q := 48445689600, lo := 1587154, hi := 3174305, k := 4010295413845, N0 := 40512618691373076885847930852851594155, pe := [(5, 1), (7, 1), (197, 1), (78341, 1), (48383287, 1), (1550142293146904357767, 1)], hprime := hprime_1193, heq := rfl },
  { C := 125067215, D := 65691648, P := 22616703679, Q := 21529448640, lo := 1587526, hi := 3175049, k := 1781773133455, N0 := 8001029058736119216400844439991064945, pe := [(5, 1), (7, 1), (47, 1), (271, 1), (291938791, 1), (61477875258056021246381, 1)], hprime := hprime_1194, heq := rfl },
  { C := 125067215, D := 65691648, P := 184088276401, Q := 175238582400, lo := 1587992, hi := 3175981, k := 14498456297185, N0 := 530077651747053090618061833387842838815, pe := [(5, 1), (7, 1), (23, 1), (658481554965283342382685507314090483, 1)], hprime := hprime_1195, heq := rfl },
  { C := 125067215, D := 65691648, P := 66373277671, Q := 63182508480, lo := 1588758, hi := 3177513, k := 5224916693815, N0 := 68908653042260066395835781670718557385, pe := [(5, 1), (7, 2), (13, 1), (721970089, 1), (788315087507, 1), (38014149674027, 1)], hprime := hprime_1196, heq := rfl },
  { C := 125067215, D := 65691648, P := 184071228191, Q := 175222353600, lo := 1590158, hi := 3180312, k := 14477367607535, N0 := 529979476038162199184942992298272456465, pe := [(5, 1), (7, 1), (23, 1), (101, 1), (22397, 1), (291039507838494286021065861229, 1)], hprime := hprime_1197, heq := rfl },
  { C := 125067215, D := 65691648, P := 86740909909, Q := 82571005440, lo := 1590716, hi := 3181429, k := 6819856596805, N0 := 117688811832673063163763857257112977595, pe := [(5, 1), (7, 1), (456903731, 1), (7359400356775629154127553107, 1)], hprime := hprime_1198, heq := rfl },
  { C := 125067215, D := 65691648, P := 12897090319, Q := 12277087200, lo := 1591025, hi := 3182048, k := 1013814619615, N0 := 2601780854621581616814702381460132385, pe := [(5, 1), (7, 1), (17, 1), (23, 1), (191507, 1), (509413, 1), (34586468237, 1), (56346250063, 1)], hprime := hprime_1199, heq := rfl }]
