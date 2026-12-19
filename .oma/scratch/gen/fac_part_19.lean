-- fac_part_19.lean (t387): gap-table entries 7600..7999 (400 entries).
-- hprime_7600.. cite the namespace-wrapped FacP prime certificates; heq := rfl.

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

private theorem hprime_7600 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (145284788372911070198089748869193, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP145284788372911070198089748869193

private theorem hprime_7601 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (337, 1), (1553, 1), (69761, 1), (263369, 1), (8539126672473517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP0.primeP1553
  · exact FacP3.primeP69761
  · exact FacP4.primeP263369
  · exact FacP19.primeP8539126672473517

private theorem hprime_7602 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (305948821027, 1), (5057464251304154389657, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP305948821027
  · exact FacP24.primeP5057464251304154389657

private theorem hprime_7603 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1888361781104988340714216514640539, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1888361781104988340714216514640539

private theorem hprime_7604 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (60509, 1), (123702653615081, 1), (252266807080121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP60509
  · exact FacP18.primeP123702653615081
  · exact FacP18.primeP252266807080121

private theorem hprime_7605 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (109, 1), (9792359989939323048468508709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP109
  · exact FacP27.primeP9792359989939323048468508709

private theorem hprime_7606 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1547290983028240098526870651206689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1547290983028240098526870651206689

private theorem hprime_7607 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1887945695541566180344188868656109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1887945695541566180344188868656109

private theorem hprime_7608 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (320135899, 1), (516801212087, 1), (11408921309293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP320135899
  · exact FacP15.primeP516801212087
  · exact FacP16.primeP11408921309293

private theorem hprime_7609 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1009823057, 1), (1868906551562456140979177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1009823057
  · exact FacP25.primeP1868906551562456140979177

private theorem hprime_7610 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (307, 1), (907, 1), (1742740183, 1), (16134636806484697, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP241
  · exact FacP0.primeP307
  · exact FacP0.primeP907
  · exact FacP11.primeP1742740183
  · exact FacP20.primeP16134636806484697

private theorem hprime_7611 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5879, 1), (187009, 1), (1716247322032167389018899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5879
  · exact FacP4.primeP187009
  · exact FacP25.primeP1716247322032167389018899

private theorem hprime_7612 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1559, 1), (465551, 1), (11989132889, 1), (999094621027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1559
  · exact FacP5.primeP465551
  · exact FacP13.primeP11989132889
  · exact FacP15.primeP999094621027

private theorem hprime_7613 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (521, 1), (12239, 1), (57977, 1), (392477823835275749561, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP521
  · exact FacP1.primeP12239
  · exact FacP2.primeP57977
  · exact FacP23.primeP392477823835275749561

private theorem hprime_7614 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (702589, 1), (2109577, 1), (5978461, 1), (212851602549683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP702589
  · exact FacP6.primeP2109577
  · exact FacP7.primeP5978461
  · exact FacP18.primeP212851602549683

private theorem hprime_7615 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1885412346239003684936194259058959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1885412346239003684936194259058959

private theorem hprime_7616 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (971, 1), (2445899, 1), (41773341613445258061139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP971
  · exact FacP6.primeP2445899
  · exact FacP24.primeP41773341613445258061139

private theorem hprime_7617 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (8707, 1), (442823, 1), (462517488409277855707, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP8707
  · exact FacP5.primeP442823
  · exact FacP23.primeP462517488409277855707

private theorem hprime_7618 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (2493401, 1), (4472800075611100019105381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2493401
  · exact FacP26.primeP4472800075611100019105381

private theorem hprime_7619 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (14979889, 1), (2062581803635123165077671, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP8.primeP14979889
  · exact FacP25.primeP2062581803635123165077671

private theorem hprime_7620 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2677783, 1), (24525323, 1), (28697368849130300051, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2677783
  · exact FacP8.primeP24525323
  · exact FacP22.primeP28697368849130300051

private theorem hprime_7621 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (3499, 1), (323591, 1), (27569041, 1), (374913489608201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP3499
  · exact FacP4.primeP323591
  · exact FacP8.primeP27569041
  · exact FacP18.primeP374913489608201

private theorem hprime_7622 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1127995777, 1), (1670298479433103213829617, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1127995777
  · exact FacP25.primeP1670298479433103213829617

private theorem hprime_7623 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11093, 1), (45247, 1), (313337362477, 1), (11979106993277, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11093
  · exact FacP2.primeP45247
  · exact FacP15.primeP313337362477
  · exact FacP16.primeP11979106993277

private theorem hprime_7624 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (22501, 1), (6756429468599, 1), (10175749892954461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP22501
  · exact FacP16.primeP6756429468599
  · exact FacP19.primeP10175749892954461

private theorem hprime_7625 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (11903856409, 1), (172559955940853789213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP13.primeP11903856409
  · exact FacP23.primeP172559955940853789213

private theorem hprime_7626 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1390384591, 1), (1354596110002313657621299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1390384591
  · exact FacP25.primeP1354596110002313657621299

private theorem hprime_7627 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (17, 1), (23, 1), (29, 1), (53, 1), (7001, 1), (1824905796257996761177177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP7001
  · exact FacP25.primeP1824905796257996761177177

private theorem hprime_7628 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1447, 1), (4608319, 1), (4215003315650733149189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP1447
  · exact FacP7.primeP4608319
  · exact FacP24.primeP4215003315650733149189

private theorem hprime_7629 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (61483, 1), (410955527893, 1), (88828949695379, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP2.primeP61483
  · exact FacP15.primeP410955527893
  · exact FacP17.primeP88828949695379

private theorem hprime_7630 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (661, 1), (98215443527645266834357651231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP28.primeP98215443527645266834357651231

private theorem hprime_7631 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (9181421, 1), (12684150679, 1), (43572040277681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP9181421
  · exact FacP13.primeP12684150679
  · exact FacP17.primeP43572040277681

private theorem hprime_7632 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (419, 1), (156592339728497, 1), (379366777970993, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP419
  · exact FacP18.primeP156592339728497
  · exact FacP18.primeP379366777970993

private theorem hprime_7633 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (55300048861, 1), (148635447260955137761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP14.primeP55300048861
  · exact FacP23.primeP148635447260955137761

private theorem hprime_7634 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (2448244879, 1), (1102896501733270749293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP12.primeP2448244879
  · exact FacP23.primeP1102896501733270749293

private theorem hprime_7635 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (113, 1), (1877, 1), (7331, 1), (18064065932686577714017, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP113
  · exact FacP0.primeP1877
  · exact FacP0.primeP7331
  · exact FacP24.primeP18064065932686577714017

private theorem hprime_7636 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (183439, 1), (635563, 1), (556516760447851868813, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP4.primeP183439
  · exact FacP5.primeP635563
  · exact FacP23.primeP556516760447851868813

private theorem hprime_7637 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (2047274856725915000170632865811, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP919
  · exact FacP28.primeP2047274856725915000170632865811

private theorem hprime_7638 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (7993962718459, 1), (33614519613455001953, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP7993962718459
  · exact FacP22.primeP33614519613455001953

private theorem hprime_7639 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (157, 1), (226003754750227980302696641679, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP28.primeP226003754750227980302696641679

private theorem hprime_7640 : ∀ q e, (q, e) ∈ [(5, 2), (13, 1), (23, 1), (2309, 1), (15091, 1), (253847521291615256281477, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP2309
  · exact FacP1.primeP15091
  · exact FacP25.primeP253847521291615256281477

private theorem hprime_7641 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (277, 1), (593, 1), (1483697, 1), (26884591673248951091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP277
  · exact FacP0.primeP593
  · exact FacP6.primeP1483697
  · exact FacP22.primeP26884591673248951091

private theorem hprime_7642 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (863, 1), (55976677307219, 1), (794309948288903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP17.primeP55976677307219
  · exact FacP18.primeP794309948288903

private theorem hprime_7643 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2599585589, 1), (23322828962051828640421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP12.primeP2599585589
  · exact FacP24.primeP23322828962051828640421

private theorem hprime_7644 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (110555583175763298432566434002227, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP29.primeP110555583175763298432566434002227

private theorem hprime_7645 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (89, 1), (15206903, 1), (16728603238251049794769, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP89
  · exact FacP8.primeP15206903
  · exact FacP24.primeP16728603238251049794769

private theorem hprime_7646 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (61, 1), (107735390416933, 1), (12430831126897111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP18.primeP107735390416933
  · exact FacP19.primeP12430831126897111

private theorem hprime_7647 : ∀ q e, (q, e) ∈ [(5, 1), (17, 1), (23, 1), (2246273, 1), (8553143, 1), (3200738293241201, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP17
  · exact FacP0.primeP23
  · exact FacP6.primeP2246273
  · exact FacP8.primeP8553143
  · exact FacP19.primeP3200738293241201

private theorem hprime_7648 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (5881, 1), (1460071, 1), (1119275033, 1), (1491972607633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP5881
  · exact FacP6.primeP1460071
  · exact FacP11.primeP1119275033
  · exact FacP15.primeP1491972607633

private theorem hprime_7649 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (263, 1), (5591, 1), (54361385087, 1), (139047419715661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP0.primeP5591
  · exact FacP14.primeP54361385087
  · exact FacP18.primeP139047419715661

private theorem hprime_7650 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (2251, 1), (7549, 1), (31391303, 1), (18428694117112607, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP2251
  · exact FacP0.primeP7549
  · exact FacP9.primeP31391303
  · exact FacP20.primeP18428694117112607

private theorem hprime_7651 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (381529823047, 1), (4920933841255072600397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP381529823047
  · exact FacP24.primeP4920933841255072600397

private theorem hprime_7652 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (331, 1), (287865863, 1), (86783271761269503019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP331
  · exact FacP10.primeP287865863
  · exact FacP23.primeP86783271761269503019

private theorem hprime_7653 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1546469287627927753196835162077489, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1546469287627927753196835162077489

private theorem hprime_7654 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1699063, 1), (23003831, 1), (44280737, 1), (1084216264349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1699063
  · exact FacP8.primeP23003831
  · exact FacP9.primeP44280737
  · exact FacP15.primeP1084216264349

private theorem hprime_7655 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10427, 1), (179944011326619020478298356257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10427
  · exact FacP28.primeP179944011326619020478298356257

private theorem hprime_7656 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (115665762151, 1), (136312680490411931761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP14.primeP115665762151
  · exact FacP23.primeP136312680490411931761

private theorem hprime_7657 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (12591698573214602461195514556041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP29.primeP12591698573214602461195514556041

private theorem hprime_7658 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (1348624629943659909302766683279, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP28.primeP1348624629943659909302766683279

private theorem hprime_7659 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (27773, 1), (36193935987247, 1), (81119828312293, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP27773
  · exact FacP17.primeP36193935987247
  · exact FacP17.primeP81119828312293

private theorem hprime_7660 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6888369881, 1), (272213529436728574850989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP6888369881
  · exact FacP25.primeP272213529436728574850989

private theorem hprime_7661 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (1260924272976268590169954501897, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1487
  · exact FacP28.primeP1260924272976268590169954501897

private theorem hprime_7662 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (17002310473, 1), (15753480847846804597069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP17002310473
  · exact FacP24.primeP15753480847846804597069

private theorem hprime_7663 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (38513903047, 1), (291483236468473005211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP13.primeP38513903047
  · exact FacP23.primeP291483236468473005211

private theorem hprime_7664 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (157, 1), (206047, 1), (22384619, 1), (52833533544996541, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP4.primeP206047
  · exact FacP8.primeP22384619
  · exact FacP20.primeP52833533544996541

private theorem hprime_7665 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (282913, 1), (615919, 1), (827480704506388488169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP282913
  · exact FacP5.primeP615919
  · exact FacP23.primeP827480704506388488169

private theorem hprime_7666 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (18498008423189, 1), (172625888580570023, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP17.primeP18498008423189
  · exact FacP20.primeP172625888580570023

private theorem hprime_7667 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4638600847, 1), (6624219255729731163727, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP12.primeP4638600847
  · exact FacP24.primeP6624219255729731163727

private theorem hprime_7668 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17513389248630763, 1), (107015431370241503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP20.primeP17513389248630763
  · exact FacP20.primeP107015431370241503

private theorem hprime_7669 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (15901, 1), (28039943, 1), (7974108882460287349, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP15901
  · exact FacP8.primeP28039943
  · exact FacP22.primeP7974108882460287349

private theorem hprime_7670 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (569, 1), (2053, 1), (7004044692505519077830863, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP569
  · exact FacP0.primeP2053
  · exact FacP26.primeP7004044692505519077830863

private theorem hprime_7671 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1493, 1), (5839, 1), (9340815421866590378031859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1493
  · exact FacP0.primeP5839
  · exact FacP26.primeP9340815421866590378031859

private theorem hprime_7672 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (109, 1), (50724449, 1), (53563186409, 1), (154234620091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP9.primeP50724449
  · exact FacP14.primeP53563186409
  · exact FacP14.primeP154234620091

private theorem hprime_7673 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (267506441384875474157197096312027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP267506441384875474157197096312027

private theorem hprime_7674 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (1051, 1), (19843, 1), (572597, 1), (112092193, 1), (3471235021, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1051
  · exact FacP1.primeP19843
  · exact FacP5.primeP572597
  · exact FacP10.primeP112092193
  · exact FacP12.primeP3471235021

private theorem hprime_7675 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (5801, 1), (13487, 1), (16091, 1), (36231557, 1), (56155423231, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP5801
  · exact FacP1.primeP13487
  · exact FacP1.primeP16091
  · exact FacP9.primeP36231557
  · exact FacP14.primeP56155423231

private theorem hprime_7676 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4261, 1), (37537729417, 1), (11705779242060435397, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4261
  · exact FacP13.primeP37537729417
  · exact FacP22.primeP11705779242060435397

private theorem hprime_7677 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (97800701963, 1), (2734834904586652601299, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP97800701963
  · exact FacP23.primeP2734834904586652601299

private theorem hprime_7678 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18483019, 1), (101293305029532966927074761, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP18483019
  · exact FacP26.primeP101293305029532966927074761

private theorem hprime_7679 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (36229, 1), (938257, 1), (34470613, 1), (1013137940453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP2.primeP36229
  · exact FacP5.primeP938257
  · exact FacP9.primeP34470613
  · exact FacP15.primeP1013137940453

private theorem hprime_7680 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (331697, 1), (31992157, 1), (176407140409469569091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP331697
  · exact FacP9.primeP31992157
  · exact FacP23.primeP176407140409469569091

private theorem hprime_7681 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (23509, 1), (710791, 1), (92525079639468480241681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23509
  · exact FacP5.primeP710791
  · exact FacP24.primeP92525079639468480241681

private theorem hprime_7682 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (18743, 1), (803687, 1), (3029757060818622425069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP1.primeP18743
  · exact FacP5.primeP803687
  · exact FacP24.primeP3029757060818622425069

private theorem hprime_7683 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (113, 1), (958482689, 1), (1328852209264495247729, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP11.primeP958482689
  · exact FacP23.primeP1328852209264495247729

private theorem hprime_7684 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (40577, 1), (168158979311, 1), (4091528516786341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP2.primeP40577
  · exact FacP14.primeP168158979311
  · exact FacP19.primeP4091528516786341

private theorem hprime_7685 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (9690403979059876712321132391323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP29.primeP9690403979059876712321132391323

private theorem hprime_7686 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (439, 1), (10760733311, 1), (246933834330779347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP229
  · exact FacP0.primeP439
  · exact FacP13.primeP10760733311
  · exact FacP21.primeP246933834330779347

private theorem hprime_7687 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (605497, 1), (2362547069450824651496791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1307
  · exact FacP5.primeP605497
  · exact FacP25.primeP2362547069450824651496791

private theorem hprime_7688 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1117, 1), (743731, 1), (321463010351142475098181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1117
  · exact FacP5.primeP743731
  · exact FacP25.primeP321463010351142475098181

private theorem hprime_7689 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (7789, 1), (75577, 1), (79466753, 1), (21333868547399, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1549
  · exact FacP0.primeP7789
  · exact FacP3.primeP75577
  · exact FacP9.primeP79466753
  · exact FacP17.primeP21333868547399

private theorem hprime_7690 : ∀ q e, (q, e) ∈ [(5, 1), (7, 4), (13, 1), (53, 1), (89, 1), (113, 1), (3900907, 1), (2613325243, 1), (53151468089, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP113
  · exact FacP7.primeP3900907
  · exact FacP12.primeP2613325243
  · exact FacP14.primeP53151468089

private theorem hprime_7691 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (3364243, 1), (3866171, 1), (511339908951375563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP7.primeP3364243
  · exact FacP7.primeP3866171
  · exact FacP21.primeP511339908951375563

private theorem hprime_7692 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (571, 1), (3527, 1), (18691173637, 1), (87250471804589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP569
  · exact FacP0.primeP571
  · exact FacP0.primeP3527
  · exact FacP13.primeP18691173637
  · exact FacP17.primeP87250471804589

private theorem hprime_7693 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (64699559, 1), (984676384187, 1), (29332282351573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP64699559
  · exact FacP15.primeP984676384187
  · exact FacP17.primeP29332282351573

private theorem hprime_7694 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1868441387931744635348961006590459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1868441387931744635348961006590459

private theorem hprime_7695 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (3743994494419127781972011580691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP499
  · exact FacP29.primeP3743994494419127781972011580691

private theorem hprime_7696 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (2572033, 1), (16203113789, 1), (23068890095129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP6.primeP2572033
  · exact FacP13.primeP16203113789
  · exact FacP17.primeP23068890095129

private theorem hprime_7697 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (151, 1), (3301, 1), (8251370993, 1), (4244396166592709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP151
  · exact FacP0.primeP3301
  · exact FacP13.primeP8251370993
  · exact FacP19.primeP4244396166592709

private theorem hprime_7698 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (9241, 1), (2674388996303, 1), (568244961965771, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP9241
  · exact FacP16.primeP2674388996303
  · exact FacP18.primeP568244961965771

private theorem hprime_7699 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (9649, 1), (92009, 1), (5123487007, 1), (6730447771877, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP9649
  · exact FacP3.primeP92009
  · exact FacP12.primeP5123487007
  · exact FacP16.primeP6730447771877

private theorem hprime_7700 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (9770077588577, 1), (57200367894578737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP16.primeP9770077588577
  · exact FacP20.primeP57200367894578737

private theorem hprime_7701 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (16427, 1), (2711944453, 1), (89345755192607731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP1.primeP16427
  · exact FacP12.primeP2711944453
  · exact FacP20.primeP89345755192607731

private theorem hprime_7702 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (1381, 1), (17359, 1), (30262872317176286602667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP0.primeP1381
  · exact FacP1.primeP17359
  · exact FacP24.primeP30262872317176286602667

private theorem hprime_7703 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (57899, 1), (24373669, 1), (1237043225804306281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1069
  · exact FacP2.primeP57899
  · exact FacP8.primeP24373669
  · exact FacP21.primeP1237043225804306281

private theorem hprime_7704 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1211170929823, 1), (9569091953280204313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP15.primeP1211170929823
  · exact FacP22.primeP9569091953280204313

private theorem hprime_7705 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4337, 1), (275131793597, 1), (1563577195324972151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4337
  · exact FacP15.primeP275131793597
  · exact FacP21.primeP1563577195324972151

private theorem hprime_7706 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (888143, 1), (2100500883166134030566757623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP888143
  · exact FacP27.primeP2100500883166134030566757623

private theorem hprime_7707 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (618643, 1), (42698609, 1), (1441217729734924793, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP618643
  · exact FacP9.primeP42698609
  · exact FacP21.primeP1441217729734924793

private theorem hprime_7708 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (5639, 1), (228953, 1), (2916841, 1), (3324476718229963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP5639
  · exact FacP4.primeP228953
  · exact FacP7.primeP2916841
  · exact FacP19.primeP3324476718229963

private theorem hprime_7709 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (7131583, 1), (325941607633, 1), (22649427715933, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP7.primeP7131583
  · exact FacP15.primeP325941607633
  · exact FacP17.primeP22649427715933

private theorem hprime_7710 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6995497, 1), (266597386327535222576444587, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP6995497
  · exact FacP27.primeP266597386327535222576444587

private theorem hprime_7711 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (149, 1), (658757902973807599776106030039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP28.primeP658757902973807599776106030039

private theorem hprime_7712 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (4920199641915224693673439764421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP29.primeP4920199641915224693673439764421

private theorem hprime_7713 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (167, 1), (151708418255311, 1), (1487892949883027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP18.primeP151708418255311
  · exact FacP19.primeP1487892949883027

private theorem hprime_7714 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61043, 1), (118967, 1), (178793, 1), (1435977908601701173, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP61043
  · exact FacP3.primeP118967
  · exact FacP4.primeP178793
  · exact FacP21.primeP1435977908601701173

private theorem hprime_7715 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1864417361896546613714277036437389, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1864417361896546613714277036437389

private theorem hprime_7716 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (337, 1), (425517426163058372096770501189, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP337
  · exact FacP28.primeP425517426163058372096770501189

private theorem hprime_7717 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2988927523, 1), (36685971922804261964129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP12.primeP2988927523
  · exact FacP24.primeP36685971922804261964129

private theorem hprime_7718 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1841057, 1), (1012361926439289751591794637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1841057
  · exact FacP27.primeP1012361926439289751591794637

private theorem hprime_7719 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (10853, 1), (2277307, 1), (417629297, 1), (1080940078241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP1.primeP10853
  · exact FacP6.primeP2277307
  · exact FacP11.primeP417629297
  · exact FacP15.primeP1080940078241

private theorem hprime_7720 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5839, 1), (319104698239868665022052756281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5839
  · exact FacP28.primeP319104698239868665022052756281

private theorem hprime_7721 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (246611, 1), (2383943, 1), (4918050311, 1), (92051010929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP246611
  · exact FacP6.primeP2383943
  · exact FacP12.primeP4918050311
  · exact FacP14.primeP92051010929

private theorem hprime_7722 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (19, 1), (53, 1), (153757, 1), (33508471, 1), (159910321831174777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP3.primeP153757
  · exact FacP9.primeP33508471
  · exact FacP20.primeP159910321831174777

private theorem hprime_7723 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (524969329, 1), (66944202078189733305257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP524969329
  · exact FacP24.primeP66944202078189733305257

private theorem hprime_7724 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4007, 1), (47207, 1), (9845651631726249813024961, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4007
  · exact FacP2.primeP47207
  · exact FacP26.primeP9845651631726249813024961

private theorem hprime_7725 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (8580702954390786502692525260117, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP29.primeP8580702954390786502692525260117

private theorem hprime_7726 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (53, 1), (1567, 1), (83339, 1), (6478647359, 1), (1850894230543, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP1567
  · exact FacP3.primeP83339
  · exact FacP12.primeP6478647359
  · exact FacP16.primeP1850894230543

private theorem hprime_7727 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (12028897, 1), (38458181, 1), (4024126994024687027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP12028897
  · exact FacP9.primeP38458181
  · exact FacP21.primeP4024126994024687027

private theorem hprime_7728 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10729, 1), (2597609617, 1), (66795058111332607613, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP10729
  · exact FacP12.primeP2597609617
  · exact FacP22.primeP66795058111332607613

private theorem hprime_7729 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (33766319, 1), (1900944584210347057710989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP9.primeP33766319
  · exact FacP25.primeP1900944584210347057710989

private theorem hprime_7730 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (701, 1), (2521633769, 1), (80996075718191628037, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP701
  · exact FacP12.primeP2521633769
  · exact FacP22.primeP80996075718191628037

private theorem hprime_7731 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (985905472945699, 1), (1887527170381809241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP985905472945699
  · exact FacP21.primeP1887527170381809241

private theorem hprime_7732 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1321, 1), (10369, 1), (7991551675446312119715433, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1321
  · exact FacP1.primeP10369
  · exact FacP26.primeP7991551675446312119715433

private theorem hprime_7733 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (579229528301, 1), (2667745821351039984589, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP579229528301
  · exact FacP23.primeP2667745821351039984589

private theorem hprime_7734 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (83, 1), (109, 1), (438467208761482570863492163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP109
  · exact FacP27.primeP438467208761482570863492163

private theorem hprime_7735 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (64150349208571336850435941492121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP64150349208571336850435941492121

private theorem hprime_7736 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (706987, 1), (3711141869, 1), (708951751702653313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP706987
  · exact FacP12.primeP3711141869
  · exact FacP21.primeP708951751702653313

private theorem hprime_7737 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (6761, 1), (244323817, 1), (4960286591346250091, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP0.primeP6761
  · exact FacP10.primeP244323817
  · exact FacP22.primeP4960286591346250091

private theorem hprime_7738 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1090690583, 1), (11441224325626190133517, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP11.primeP1090690583
  · exact FacP24.primeP11441224325626190133517

private theorem hprime_7739 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (164201, 1), (407493451451, 1), (22689698416844839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP164201
  · exact FacP15.primeP407493451451
  · exact FacP20.primeP22689698416844839

private theorem hprime_7740 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1545134498068179438714052885220459, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1545134498068179438714052885220459

private theorem hprime_7741 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3088626725886349, 1), (85989269799116113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP3088626725886349
  · exact FacP20.primeP85989269799116113

private theorem hprime_7742 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (37, 1), (129643, 1), (28804056257, 1), (6489109893327161, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP37
  · exact FacP3.primeP129643
  · exact FacP13.primeP28804056257
  · exact FacP19.primeP6489109893327161

private theorem hprime_7743 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (25439, 1), (40163, 1), (165391, 1), (2256413, 1), (54774971071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP25439
  · exact FacP2.primeP40163
  · exact FacP4.primeP165391
  · exact FacP6.primeP2256413
  · exact FacP14.primeP54774971071

private theorem hprime_7744 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (10636026601, 1), (34404324407, 1), (5079064720187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP10636026601
  · exact FacP13.primeP34404324407
  · exact FacP16.primeP5079064720187

private theorem hprime_7745 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (140102444579, 1), (13264905922124417001341, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP140102444579
  · exact FacP24.primeP13264905922124417001341

private theorem hprime_7746 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (113, 1), (941, 1), (58738813429, 1), (4877437770285467, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP113
  · exact FacP0.primeP941
  · exact FacP14.primeP58738813429
  · exact FacP19.primeP4877437770285467

private theorem hprime_7747 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (79907, 1), (84051287, 1), (1218753585179654963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP227
  · exact FacP3.primeP79907
  · exact FacP9.primeP84051287
  · exact FacP21.primeP1218753585179654963

private theorem hprime_7748 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (14439549960918109671640730045287, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP29.primeP14439549960918109671640730045287

private theorem hprime_7749 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (29095255457417, 1), (63846156727495957027, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP29095255457417
  · exact FacP22.primeP63846156727495957027

private theorem hprime_7750 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (191, 1), (28499, 1), (145460291, 1), (10811158052930633, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP2.primeP28499
  · exact FacP10.primeP145460291
  · exact FacP19.primeP10811158052930633

private theorem hprime_7751 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (83, 1), (15413, 1), (1834331761, 1), (839328383038267, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP1.primeP15413
  · exact FacP12.primeP1834331761
  · exact FacP18.primeP839328383038267

private theorem hprime_7752 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (63739079, 1), (20855039857, 1), (82178767116659, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP9.primeP63739079
  · exact FacP13.primeP20855039857
  · exact FacP17.primeP82178767116659

private theorem hprime_7753 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2953, 1), (279143, 1), (157091712103, 1), (14340501634457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2953
  · exact FacP4.primeP279143
  · exact FacP14.primeP157091712103
  · exact FacP17.primeP14340501634457

private theorem hprime_7754 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 3), (53, 1), (229926493, 1), (270987622157048837653, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP10.primeP229926493
  · exact FacP23.primeP270987622157048837653

private theorem hprime_7755 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (3974640882573840727381551570967, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP467
  · exact FacP29.primeP3974640882573840727381551570967

private theorem hprime_7756 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (241, 1), (30127202797, 1), (1338379357734202237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP241
  · exact FacP13.primeP30127202797
  · exact FacP21.primeP1338379357734202237

private theorem hprime_7757 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (15253168584162259, 1), (17382522065956903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP15253168584162259
  · exact FacP20.primeP17382522065956903

private theorem hprime_7758 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (11113366912694280620653476631327, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP29.primeP11113366912694280620653476631327

private theorem hprime_7759 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (193, 1), (599, 1), (861881, 1), (1114591, 1), (12848567, 1), (14612569, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP0.primeP193
  · exact FacP0.primeP599
  · exact FacP5.primeP861881
  · exact FacP6.primeP1114591
  · exact FacP8.primeP12848567
  · exact FacP8.primeP14612569

private theorem hprime_7760 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (140909, 1), (13167947255717761807505355301, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP140909
  · exact FacP27.primeP13167947255717761807505355301

private theorem hprime_7761 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (601, 1), (883, 1), (3496192246105387421251020473, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP0.primeP883
  · exact FacP27.primeP3496192246105387421251020473

private theorem hprime_7762 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (4523, 1), (17436833, 1), (163940719, 1), (913952165237, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP4523
  · exact FacP8.primeP17436833
  · exact FacP10.primeP163940719
  · exact FacP15.primeP913952165237

private theorem hprime_7763 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (36303859351159, 1), (1648302796670614241, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP17.primeP36303859351159
  · exact FacP21.primeP1648302796670614241

private theorem hprime_7764 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (80640539572198189995298991708783, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP29.primeP80640539572198189995298991708783

private theorem hprime_7765 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (419609, 1), (1021081, 1), (5826109988173545737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP5.primeP419609
  · exact FacP6.primeP1021081
  · exact FacP22.primeP5826109988173545737

private theorem hprime_7766 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1289, 1), (1297, 1), (6827, 1), (3778884982830268718443, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP1289
  · exact FacP0.primeP1297
  · exact FacP0.primeP6827
  · exact FacP24.primeP3778884982830268718443

private theorem hprime_7767 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (131303, 1), (14117597063287061206133888503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP131303
  · exact FacP27.primeP14117597063287061206133888503

private theorem hprime_7768 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (31, 1), (826151258711, 1), (9767926692529170181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP15.primeP826151258711
  · exact FacP22.primeP9767926692529170181

private theorem hprime_7769 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (274103, 1), (38349317, 1), (237327930426556423, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP743
  · exact FacP4.primeP274103
  · exact FacP9.primeP38349317
  · exact FacP20.primeP237327930426556423

private theorem hprime_7770 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (691663117, 1), (2679224405602269047179127, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP691663117
  · exact FacP25.primeP2679224405602269047179127

private theorem hprime_7771 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (358730557, 1), (5165564296971408670773187, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP358730557
  · exact FacP26.primeP5165564296971408670773187

private theorem hprime_7772 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (1786495769529180782150363109947, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP28.primeP1786495769529180782150363109947

private theorem hprime_7773 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (26359519547, 1), (5405969054196036321119, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP26359519547
  · exact FacP24.primeP5405969054196036321119

private theorem hprime_7774 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (13109, 1), (240724548868625266273455973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP587
  · exact FacP1.primeP13109
  · exact FacP26.primeP240724548868625266273455973

private theorem hprime_7775 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11287, 1), (164102192872731247143378115997, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP11287
  · exact FacP28.primeP164102192872731247143378115997

private theorem hprime_7776 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (71414625127, 1), (15336836498455808737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP14.primeP71414625127
  · exact FacP22.primeP15336836498455808737

private theorem hprime_7777 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (4801, 1), (23537, 1), (143477, 1), (232630821396468871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP491
  · exact FacP0.primeP4801
  · exact FacP1.primeP23537
  · exact FacP3.primeP143477
  · exact FacP20.primeP232630821396468871

private theorem hprime_7778 : ∀ q e, (q, e) ∈ [(5, 3), (7, 1), (19, 1), (1517711071879, 1), (16161437070071557499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP15.primeP1517711071879
  · exact FacP22.primeP16161437070071557499

private theorem hprime_7779 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1249, 1), (246752894293, 1), (39782237437459687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP1249
  · exact FacP14.primeP246752894293
  · exact FacP20.primeP39782237437459687

private theorem hprime_7780 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (349499, 1), (7621111, 1), (40885462403225360903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP4.primeP349499
  · exact FacP7.primeP7621111
  · exact FacP22.primeP40885462403225360903

private theorem hprime_7781 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1109962067, 1), (20092922538667511150999, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP11.primeP1109962067
  · exact FacP24.primeP20092922538667511150999

private theorem hprime_7782 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1850910432164654187056944999940989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1850910432164654187056944999940989

private theorem hprime_7783 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5164189, 1), (2627639821, 1), (136392684512919511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP5164189
  · exact FacP12.primeP2627639821
  · exact FacP20.primeP136392684512919511

private theorem hprime_7784 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 2), (503, 1), (152777, 1), (1406786921520991547281, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP503
  · exact FacP3.primeP152777
  · exact FacP23.primeP1406786921520991547281

private theorem hprime_7785 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (27127, 1), (1229348921963, 1), (7925806284350077, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP27127
  · exact FacP15.primeP1229348921963
  · exact FacP19.primeP7925806284350077

private theorem hprime_7786 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (2153811459461893148047764231601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP28.primeP2153811459461893148047764231601

private theorem hprime_7787 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (35059, 1), (40937567840707574948967239, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1289
  · exact FacP2.primeP35059
  · exact FacP26.primeP40937567840707574948967239

private theorem hprime_7788 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (87293, 1), (516800949170034527192752853, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP3.primeP87293
  · exact FacP27.primeP516800949170034527192752853

private theorem hprime_7789 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (31, 1), (53, 1), (1033, 1), (485316276959154947679212797, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1033
  · exact FacP27.primeP485316276959154947679212797

private theorem hprime_7790 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (197, 1), (277, 1), (3821, 1), (4307876147, 1), (66411294011723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP277
  · exact FacP0.primeP3821
  · exact FacP12.primeP4307876147
  · exact FacP17.primeP66411294011723

private theorem hprime_7791 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1373, 1), (359177398874477, 1), (3749743389354329, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1373
  · exact FacP18.primeP359177398874477
  · exact FacP19.primeP3749743389354329

private theorem hprime_7792 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (310017649, 1), (22674275257178418604207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP263
  · exact FacP10.primeP310017649
  · exact FacP24.primeP22674275257178418604207

private theorem hprime_7793 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (719, 1), (33816961806581, 1), (120493927228921, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP0.primeP719
  · exact FacP17.primeP33816961806581
  · exact FacP18.primeP120493927228921

private theorem hprime_7794 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (13612071922061, 1), (130208896914614333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP17.primeP13612071922061
  · exact FacP20.primeP130208896914614333

private theorem hprime_7795 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (152817331, 1), (26937662418732952057481, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP449
  · exact FacP10.primeP152817331
  · exact FacP24.primeP26937662418732952057481

private theorem hprime_7796 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 2), (41, 1), (53, 1), (41684893, 1), (11882892114710264199833, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP9.primeP41684893
  · exact FacP24.primeP11882892114710264199833

private theorem hprime_7797 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (81058793, 1), (26414112013228962593971, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP863
  · exact FacP9.primeP81058793
  · exact FacP24.primeP26414112013228962593971

private theorem hprime_7798 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (7552001, 1), (37070270129, 1), (388193863620463, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP7.primeP7552001
  · exact FacP13.primeP37070270129
  · exact FacP18.primeP388193863620463

private theorem hprime_7799 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (2437, 1), (1004141, 1), (926875991, 1), (2217667000841, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP0.primeP2437
  · exact FacP5.primeP1004141
  · exact FacP11.primeP926875991
  · exact FacP16.primeP2217667000841

private theorem hprime_7800 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (601, 1), (53479, 1), (33636418069, 1), (74279146168943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP601
  · exact FacP2.primeP53479
  · exact FacP13.primeP33636418069
  · exact FacP17.primeP74279146168943

private theorem hprime_7801 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3764197, 1), (350184607, 1), (864060689, 1), (1621191139, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3764197
  · exact FacP10.primeP350184607
  · exact FacP11.primeP864060689
  · exact FacP11.primeP1621191139

private theorem hprime_7802 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (16963870837, 1), (15547912154126122876871, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP16963870837
  · exact FacP24.primeP15547912154126122876871

private theorem hprime_7803 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (396671829331, 1), (150114565111870166519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP15.primeP396671829331
  · exact FacP23.primeP150114565111870166519

private theorem hprime_7804 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (619, 1), (7868073849475681553114937439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP0.primeP619
  · exact FacP27.primeP7868073849475681553114937439

private theorem hprime_7805 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (144274889228579, 1), (41644134116304053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP18.primeP144274889228579
  · exact FacP20.primeP41644134116304053

private theorem hprime_7806 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1789, 1), (32749, 1), (31496181225695927949233449, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1789
  · exact FacP2.primeP32749
  · exact FacP26.primeP31496181225695927949233449

private theorem hprime_7807 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (311, 1), (2906942811209204999424850109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP0.primeP311
  · exact FacP27.primeP2906942811209204999424850109

private theorem hprime_7808 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (90007, 1), (706898070176246591715792763, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP90007
  · exact FacP27.primeP706898070176246591715792763

private theorem hprime_7809 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (43, 1), (53, 1), (4507, 1), (79998915317387140703975081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP4507
  · exact FacP26.primeP79998915317387140703975081

private theorem hprime_7810 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (626251, 1), (2945980308354478997649810839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP626251
  · exact FacP27.primeP2945980308354478997649810839

private theorem hprime_7811 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (31963, 1), (1088957318390724851802649901, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP31963
  · exact FacP27.primeP1088957318390724851802649901

private theorem hprime_7812 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (3499, 1), (53633, 1), (58855756197432322718731, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP0.primeP3499
  · exact FacP2.primeP53633
  · exact FacP24.primeP58855756197432322718731

private theorem hprime_7813 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (71881, 1), (1115611784236961591584826303, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP3.primeP71881
  · exact FacP27.primeP1115611784236961591584826303

private theorem hprime_7814 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (21059459, 1), (87578807238591778491417421, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP21059459
  · exact FacP26.primeP87578807238591778491417421

private theorem hprime_7815 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (4817, 1), (5615179, 1), (64249144575978718093, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1061
  · exact FacP0.primeP4817
  · exact FacP7.primeP5615179
  · exact FacP22.primeP64249144575978718093

private theorem hprime_7816 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1249, 1), (47615245259906560889393150881, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1249
  · exact FacP28.primeP47615245259906560889393150881

private theorem hprime_7817 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (124560197, 1), (778983871017749848717963, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP10.primeP124560197
  · exact FacP25.primeP778983871017749848717963

private theorem hprime_7818 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (157, 1), (115839490457, 1), (2472313813300355701, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP157
  · exact FacP14.primeP115839490457
  · exact FacP21.primeP2472313813300355701

private theorem hprime_7819 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (191, 1), (4413781, 1), (91478890387, 1), (1838542682839, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP7.primeP4413781
  · exact FacP14.primeP91478890387
  · exact FacP16.primeP1838542682839

private theorem hprime_7820 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (9841124387, 1), (26755491077179047213001, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP13.primeP9841124387
  · exact FacP24.primeP26755491077179047213001

private theorem hprime_7821 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (149, 1), (1153, 1), (119747, 1), (5269979629667838840263, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP1153
  · exact FacP3.primeP119747
  · exact FacP24.primeP5269979629667838840263

private theorem hprime_7822 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (194528767, 1), (1382373857, 1), (6853201544973631, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP194528767
  · exact FacP11.primeP1382373857
  · exact FacP19.primeP6853201544973631

private theorem hprime_7823 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (61184521, 1), (20117993981, 1), (1497128227059209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP61184521
  · exact FacP13.primeP20117993981
  · exact FacP19.primeP1497128227059209

private theorem hprime_7824 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (5132502142350095472733272741601, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP29.primeP5132502142350095472733272741601

private theorem hprime_7825 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (479, 1), (15199957, 1), (8725768355650369428907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP479
  · exact FacP8.primeP15199957
  · exact FacP24.primeP8725768355650369428907

private theorem hprime_7826 : ∀ q e, (q, e) ∈ [(5, 2), (7, 1), (13, 1), (23, 1), (36037062068383, 1), (106744307788994567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP17.primeP36037062068383
  · exact FacP20.primeP106744307788994567

private theorem hprime_7827 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (132895486403, 1), (38398058774657793083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP14.primeP132895486403
  · exact FacP22.primeP38398058774657793083

private theorem hprime_7828 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (75193, 1), (91801, 1), (191507, 1), (1167861283527527909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP75193
  · exact FacP3.primeP91801
  · exact FacP4.primeP191507
  · exact FacP21.primeP1167861283527527909

private theorem hprime_7829 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (942983, 1), (469405073, 1), (143487940294236169, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP5.primeP942983
  · exact FacP11.primeP469405073
  · exact FacP20.primeP143487940294236169

private theorem hprime_7830 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1187, 1), (9637642858429603669994703637, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP1187
  · exact FacP27.primeP9637642858429603669994703637

private theorem hprime_7831 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (193, 1), (341980386084297208706395087531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP193
  · exact FacP28.primeP341980386084297208706395087531

private theorem hprime_7832 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (5419, 1), (1211411, 1), (4449176609, 1), (9004799835067, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5419
  · exact FacP6.primeP1211411
  · exact FacP12.primeP4449176609
  · exact FacP16.primeP9004799835067

private theorem hprime_7833 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (11389347209, 1), (269853432407334939629, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP599
  · exact FacP13.primeP11389347209
  · exact FacP23.primeP269853432407334939629

private theorem hprime_7834 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1777, 1), (3373, 1), (91583, 1), (165426208754644371019, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP1777
  · exact FacP0.primeP3373
  · exact FacP3.primeP91583
  · exact FacP23.primeP165426208754644371019

private theorem hprime_7835 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 2), (307, 1), (34180225001177, 1), (472839262460711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP307
  · exact FacP17.primeP34180225001177
  · exact FacP18.primeP472839262460711

private theorem hprime_7836 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (53744030212217, 1), (33608742230774983, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1019
  · exact FacP17.primeP53744030212217
  · exact FacP20.primeP33608742230774983

private theorem hprime_7837 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (1013, 1), (26459, 1), (27809890575623338125527, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP1013
  · exact FacP1.primeP26459
  · exact FacP24.primeP27809890575623338125527

private theorem hprime_7838 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 3), (53, 1), (347, 1), (136417, 1), (1430054599, 1), (160863567126211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP3.primeP136417
  · exact FacP11.primeP1430054599
  · exact FacP18.primeP160863567126211

private theorem hprime_7839 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1153, 1), (163661, 1), (336276132322358232872537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1153
  · exact FacP4.primeP163661
  · exact FacP25.primeP336276132322358232872537

private theorem hprime_7840 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (75955069, 1), (24223744679410726686948181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP75955069
  · exact FacP26.primeP24223744679410726686948181

private theorem hprime_7841 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1839692167449261878862862975073989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1839692167449261878862862975073989

private theorem hprime_7842 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (751, 1), (124136923, 1), (130677511554097149133, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP751
  · exact FacP10.primeP124136923
  · exact FacP23.primeP130677511554097149133

private theorem hprime_7843 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (16222113917, 1), (143353513663170705547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP13.primeP16222113917
  · exact FacP23.primeP143353513663170705547

private theorem hprime_7844 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1637, 1), (289439, 1), (554532237400877291350559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1637
  · exact FacP4.primeP289439
  · exact FacP25.primeP554532237400877291350559

private theorem hprime_7845 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (8802869, 1), (2567444003, 1), (41880794942039, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP8.primeP8802869
  · exact FacP12.primeP2567444003
  · exact FacP17.primeP41880794942039

private theorem hprime_7846 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3967, 1), (255137, 1), (373806172321, 1), (4079916456151, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3967
  · exact FacP4.primeP255137
  · exact FacP15.primeP373806172321
  · exact FacP16.primeP4079916456151

private theorem hprime_7847 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (63401616181716357118248560045521, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP63401616181716357118248560045521

private theorem hprime_7848 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4943, 1), (82307, 1), (4518838903952319682229959, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP4943
  · exact FacP3.primeP82307
  · exact FacP26.primeP4518838903952319682229959

private theorem hprime_7849 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (103903, 1), (17691490864259837880513459563, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP103903
  · exact FacP27.primeP17691490864259837880513459563

private theorem hprime_7850 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (492421, 1), (95014859, 1), (39286014440526475681, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP492421
  · exact FacP9.primeP95014859
  · exact FacP22.primeP39286014440526475681

private theorem hprime_7851 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 2), (19, 1), (53, 1), (90164831948249, 1), (1684192634370347, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP17.primeP90164831948249
  · exact FacP19.primeP1684192634370347

private theorem hprime_7852 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (337, 1), (1301, 1), (1861, 1), (459167, 1), (882136967396821, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP83
  · exact FacP0.primeP337
  · exact FacP0.primeP1301
  · exact FacP0.primeP1861
  · exact FacP5.primeP459167
  · exact FacP18.primeP882136967396821

private theorem hprime_7853 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (109, 1), (106805989567267184600902498443907, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP109
  · exact FacP29.primeP106805989567267184600902498443907

private theorem hprime_7854 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (6538446088783943348332923219469, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP29.primeP6538446088783943348332923219469

private theorem hprime_7855 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (23, 1), (31, 1), (1487, 1), (774691230557779449813973033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP1487
  · exact FacP27.primeP774691230557779449813973033

private theorem hprime_7856 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (860907540402827, 1), (2992160419967209, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP18.primeP860907540402827
  · exact FacP19.primeP2992160419967209

private theorem hprime_7857 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1131697051215491, 1), (1622801664739066129, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP1131697051215491
  · exact FacP21.primeP1622801664739066129

private theorem hprime_7858 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (45952568863687, 1), (64556838345585203, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP619
  · exact FacP17.primeP45952568863687
  · exact FacP20.primeP64556838345585203

private theorem hprime_7859 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4291765969, 1), (427838829216379707275081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4291765969
  · exact FacP25.primeP427838829216379707275081

private theorem hprime_7860 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (1993637, 1), (208301129, 1), (2614194268096373, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP6.primeP1993637
  · exact FacP10.primeP208301129
  · exact FacP19.primeP2614194268096373

private theorem hprime_7861 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1611593, 1), (1139035686954049209636607013, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1611593
  · exact FacP27.primeP1139035686954049209636607013

private theorem hprime_7862 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (362157421, 1), (18037658936121801613639, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP281
  · exact FacP10.primeP362157421
  · exact FacP24.primeP18037658936121801613639

private theorem hprime_7863 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (19469, 1), (13466749294978540787749973323, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP19469
  · exact FacP27.primeP13466749294978540787749973323

private theorem hprime_7864 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (33940493, 1), (7246437207258129649019609, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP9.primeP33940493
  · exact FacP26.primeP7246437207258129649019609

private theorem hprime_7865 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (455658977, 1), (309778003275561280654109, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP455658977
  · exact FacP25.primeP309778003275561280654109

private theorem hprime_7866 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1543, 1), (2137, 1), (556463821755971407063371829, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1543
  · exact FacP0.primeP2137
  · exact FacP27.primeP556463821755971407063371829

private theorem hprime_7867 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (991, 1), (1459, 1), (1831, 1), (162011, 1), (304151, 1), (73631083381, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP0.primeP991
  · exact FacP0.primeP1459
  · exact FacP0.primeP1831
  · exact FacP4.primeP162011
  · exact FacP4.primeP304151
  · exact FacP14.primeP73631083381

private theorem hprime_7868 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (28031, 1), (69593, 1), (290138791, 1), (2185320103361, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1483
  · exact FacP1.primeP28031
  · exact FacP3.primeP69593
  · exact FacP10.primeP290138791
  · exact FacP16.primeP2185320103361

private theorem hprime_7869 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (36073, 1), (63191199439539679693610759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP677
  · exact FacP2.primeP36073
  · exact FacP26.primeP63191199439539679693610759

private theorem hprime_7870 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (39855043, 1), (46010747322933664502211973, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP9.primeP39855043
  · exact FacP26.primeP46010747322933664502211973

private theorem hprime_7871 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 1), (43, 2), (53, 1), (197, 1), (6967, 1), (844523, 1), (4214802929931031, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP0.primeP197
  · exact FacP0.primeP6967
  · exact FacP5.primeP844523
  · exact FacP19.primeP4214802929931031

private theorem hprime_7872 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (11587, 1), (59362880821, 1), (3176920476840163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP1.primeP11587
  · exact FacP14.primeP59362880821
  · exact FacP19.primeP3176920476840163

private theorem hprime_7873 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (2593885409, 1), (3153212941, 1), (305768851207, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP733
  · exact FacP12.primeP2593885409
  · exact FacP12.primeP3153212941
  · exact FacP15.primeP305768851207

private theorem hprime_7874 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (113, 1), (47713, 1), (2556121617396788581016167, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP2.primeP47713
  · exact FacP25.primeP2556121617396788581016167

private theorem hprime_7875 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2999, 1), (216641, 1), (87056367161, 1), (32403096254591, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2999
  · exact FacP4.primeP216641
  · exact FacP14.primeP87056367161
  · exact FacP17.primeP32403096254591

private theorem hprime_7876 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (594422609072135486297625335083, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3083
  · exact FacP28.primeP594422609072135486297625335083

private theorem hprime_7877 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (53, 1), (37396297582430294420849710441111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP37396297582430294420849710441111

private theorem hprime_7878 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (17609, 1), (87587, 1), (37549943, 1), (10323272758531, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP1.primeP17609
  · exact FacP3.primeP87587
  · exact FacP9.primeP37549943
  · exact FacP16.primeP10323272758531

private theorem hprime_7879 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1384849, 1), (90813561563, 1), (14568625023036257, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP1384849
  · exact FacP14.primeP90813561563
  · exact FacP19.primeP14568625023036257

private theorem hprime_7880 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (947, 1), (45569, 1), (53536815385001663905111, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP0.primeP947
  · exact FacP2.primeP45569
  · exact FacP24.primeP53536815385001663905111

private theorem hprime_7881 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1352388893831, 1), (1122445701805667633519, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP15.primeP1352388893831
  · exact FacP23.primeP1122445701805667633519

private theorem hprime_7882 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5650790511553069, 1), (324157814060719711, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP19.primeP5650790511553069
  · exact FacP21.primeP324157814060719711

private theorem hprime_7883 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (67160773, 1), (71961792538129801091567, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP379
  · exact FacP9.primeP67160773
  · exact FacP24.primeP71961792538129801091567

private theorem hprime_7884 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (67, 1), (229729854710726307376126706033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP28.primeP229729854710726307376126706033

private theorem hprime_7885 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (261625050299472095314807070156537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP29.primeP261625050299472095314807070156537

private theorem hprime_7886 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6121, 1), (8131601503657802750492902259, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP6121
  · exact FacP27.primeP8131601503657802750492902259

private theorem hprime_7887 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4639, 1), (20771452574538475585648729949, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP4639
  · exact FacP27.primeP20771452574538475585648729949

private theorem hprime_7888 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (42570200833584783052010167383163, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP29.primeP42570200833584783052010167383163

private theorem hprime_7889 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (1873, 1), (1711348320542379768686279273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP571
  · exact FacP0.primeP1873
  · exact FacP27.primeP1711348320542379768686279273

private theorem hprime_7890 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (49625578183, 1), (55794011220692612053, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP14.primeP49625578183
  · exact FacP22.primeP55794011220692612053

private theorem hprime_7891 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (754639, 1), (2424799542649833301214729851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP754639
  · exact FacP27.primeP2424799542649833301214729851

private theorem hprime_7892 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1621, 1), (951805636200337343023809700859, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1621
  · exact FacP28.primeP951805636200337343023809700859

private theorem hprime_7893 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1829624884752966011022197284277689, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1829624884752966011022197284277689

private theorem hprime_7894 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (4113887777, 1), (444716356007587219996667, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP4113887777
  · exact FacP25.primeP444716356007587219996667

private theorem hprime_7895 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3187, 1), (5943097, 1), (9644681503, 1), (10014838068317, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3187
  · exact FacP7.primeP5943097
  · exact FacP13.primeP9644681503
  · exact FacP16.primeP10014838068317

private theorem hprime_7896 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (89, 1), (439, 1), (825247, 1), (8120591, 1), (104266844449331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP89
  · exact FacP0.primeP439
  · exact FacP5.primeP825247
  · exact FacP7.primeP8120591
  · exact FacP17.primeP104266844449331

private theorem hprime_7897 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3037, 1), (602260915754415375833715462847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP3037
  · exact FacP28.primeP602260915754415375833715462847

private theorem hprime_7898 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1972435997599, 1), (8204810351701728647, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP113
  · exact FacP16.primeP1972435997599
  · exact FacP22.primeP8204810351701728647

private theorem hprime_7899 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 2), (53, 1), (3001, 1), (13665571, 1), (9501599866737219113, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP3001
  · exact FacP8.primeP13665571
  · exact FacP22.primeP9501599866737219113

private theorem hprime_7900 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (883, 1), (2070537562080253669658360436523, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP883
  · exact FacP28.primeP2070537562080253669658360436523

private theorem hprime_7901 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (45728582993, 1), (39973897506572222415623, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP14.primeP45728582993
  · exact FacP24.primeP39973897506572222415623

private theorem hprime_7902 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (107, 1), (109, 1), (8389, 1), (37893988715208475645559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP107
  · exact FacP0.primeP109
  · exact FacP0.primeP8389
  · exact FacP24.primeP37893988715208475645559

private theorem hprime_7903 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1117, 1), (4027, 1), (38134277, 1), (10654313945488705273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1117
  · exact FacP0.primeP4027
  · exact FacP9.primeP38134277
  · exact FacP22.primeP10654313945488705273

private theorem hprime_7904 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (353, 1), (1283, 1), (11627885720794644601027313, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP347
  · exact FacP0.primeP353
  · exact FacP0.primeP1283
  · exact FacP26.primeP11627885720794644601027313

private theorem hprime_7905 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (37, 1), (281, 1), (102090256566461, 1), (10961607394785577, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP37
  · exact FacP0.primeP281
  · exact FacP17.primeP102090256566461
  · exact FacP19.primeP10961607394785577

private theorem hprime_7906 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2351, 1), (442237, 1), (2067187, 1), (849881511957955511, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2351
  · exact FacP5.primeP442237
  · exact FacP6.primeP2067187
  · exact FacP21.primeP849881511957955511

private theorem hprime_7907 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1200685897, 1), (1521181581356309407487087, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP11.primeP1200685897
  · exact FacP25.primeP1521181581356309407487087

private theorem hprime_7908 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (151, 1), (85846135835121905310279968461, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP28.primeP85846135835121905310279968461

private theorem hprime_7909 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (62954486022377879255354029509721, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP29.primeP62954486022377879255354029509721

private theorem hprime_7910 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (139, 1), (151, 1), (165293, 1), (4259063, 1), (16909189569402181, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP139
  · exact FacP0.primeP151
  · exact FacP4.primeP165293
  · exact FacP7.primeP4259063
  · exact FacP20.primeP16909189569402181

private theorem hprime_7911 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (372689, 1), (5524430537833, 1), (886674143844847, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP372689
  · exact FacP16.primeP5524430537833
  · exact FacP18.primeP886674143844847

private theorem hprime_7912 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (631, 1), (1447, 1), (912859, 1), (1441559541524495747, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP631
  · exact FacP0.primeP1447
  · exact FacP5.primeP912859
  · exact FacP21.primeP1441559541524495747

private theorem hprime_7913 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (447404481848809, 1), (4079189882541217651, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP18.primeP447404481848809
  · exact FacP21.primeP4079189882541217651

private theorem hprime_7914 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (55603, 1), (5122669, 1), (492814278298794290029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP55603
  · exact FacP7.primeP5122669
  · exact FacP23.primeP492814278298794290029

private theorem hprime_7915 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (29, 2), (53, 1), (76777, 1), (4036852464375164254830661, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP3.primeP76777
  · exact FacP25.primeP4036852464375164254830661

private theorem hprime_7916 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (601, 1), (5779, 1), (2337738167, 1), (536317717382927, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP419
  · exact FacP0.primeP601
  · exact FacP0.primeP5779
  · exact FacP12.primeP2337738167
  · exact FacP18.primeP536317717382927

private theorem hprime_7917 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (821, 1), (29491741, 1), (198383609, 1), (152601357499, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP0.primeP821
  · exact FacP9.primeP29491741
  · exact FacP10.primeP198383609
  · exact FacP14.primeP152601357499

private theorem hprime_7918 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4793, 1), (110289757, 1), (118983249111074983571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP4793
  · exact FacP10.primeP110289757
  · exact FacP23.primeP118983249111074983571

private theorem hprime_7919 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (19, 1), (23, 1), (226706982233, 1), (1919627383830657503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP19
  · exact FacP0.primeP23
  · exact FacP14.primeP226706982233
  · exact FacP21.primeP1919627383830657503

private theorem hprime_7920 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6344079589, 1), (12796002204459351629749, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP12.primeP6344079589
  · exact FacP24.primeP12796002204459351629749

private theorem hprime_7921 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (941, 1), (329053, 1), (6870470996247820745149, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP857
  · exact FacP0.primeP941
  · exact FacP4.primeP329053
  · exact FacP24.primeP6870470996247820745149

private theorem hprime_7922 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (61, 1), (22073, 1), (196901911, 1), (129738954675205691, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP1.primeP22073
  · exact FacP10.primeP196901911
  · exact FacP20.primeP129738954675205691

private theorem hprime_7923 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (2092872033625598704503164940929, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP28.primeP2092872033625598704503164940929

private theorem hprime_7924 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (109, 1), (619, 1), (849989573711, 1), (15711137766703, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP619
  · exact FacP15.primeP849989573711
  · exact FacP17.primeP15711137766703

private theorem hprime_7925 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (353, 1), (2243, 1), (93251, 1), (163486588298428718171, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP0.primeP353
  · exact FacP0.primeP2243
  · exact FacP3.primeP93251
  · exact FacP23.primeP163486588298428718171

private theorem hprime_7926 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (51241, 1), (96323167, 1), (369267970081005599137, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP2.primeP51241
  · exact FacP9.primeP96323167
  · exact FacP23.primeP369267970081005599137

private theorem hprime_7927 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (714169, 1), (9633519167, 1), (264908060429100043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP714169
  · exact FacP13.primeP9633519167
  · exact FacP21.primeP264908060429100043

private theorem hprime_7928 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (2212658567960861, 1), (2244173277254297, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP367
  · exact FacP19.primeP2212658567960861
  · exact FacP19.primeP2244173277254297

private theorem hprime_7929 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (311, 1), (9871, 1), (5774911, 1), (1457111533, 1), (10076057059, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP311
  · exact FacP1.primeP9871
  · exact FacP7.primeP5774911
  · exact FacP11.primeP1457111533
  · exact FacP13.primeP10076057059

private theorem hprime_7930 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (8609, 1), (36407473, 1), (178931047, 1), (32480440599071, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP8609
  · exact FacP9.primeP36407473
  · exact FacP10.primeP178931047
  · exact FacP17.primeP32480440599071

private theorem hprime_7931 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (47881, 1), (2077971253, 1), (12052128784503817, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP2.primeP47881
  · exact FacP12.primeP2077971253
  · exact FacP19.primeP12052128784503817

private theorem hprime_7932 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 2), (23227, 1), (1479275249562004721149341989, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP23227
  · exact FacP27.primeP1479275249562004721149341989

private theorem hprime_7933 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (43, 1), (53, 1), (1472799825292219, 1), (1513302054966943, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP19.primeP1472799825292219
  · exact FacP19.primeP1513302054966943

private theorem hprime_7934 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (290952913, 1), (34005847087, 1), (6345731003791, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP10.primeP290952913
  · exact FacP13.primeP34005847087
  · exact FacP16.primeP6345731003791

private theorem hprime_7935 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (7109, 1), (1636016491792008024894229137097, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP7109
  · exact FacP28.primeP1636016491792008024894229137097

private theorem hprime_7936 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (11414621, 1), (11893991913101, 1), (13408165576759, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP11414621
  · exact FacP16.primeP11893991913101
  · exact FacP17.primeP13408165576759

private theorem hprime_7937 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (839, 1), (4454479632049, 1), (25633653883469851, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP839
  · exact FacP16.primeP4454479632049
  · exact FacP20.primeP25633653883469851

private theorem hprime_7938 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (21929424788628516884852528438033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP21929424788628516884852528438033

private theorem hprime_7939 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (53, 1), (137, 1), (293, 1), (761, 1), (1949493353, 1), (79141528959457, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP0.primeP137
  · exact FacP0.primeP293
  · exact FacP0.primeP761
  · exact FacP12.primeP1949493353
  · exact FacP17.primeP79141528959457

private theorem hprime_7940 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (527123, 1), (3452763100386944346951729383, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP527123
  · exact FacP27.primeP3452763100386944346951729383

private theorem hprime_7941 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1819473826460852516476556239918159, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1819473826460852516476556239918159

private theorem hprime_7942 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1487, 1), (3829729, 1), (5391209, 1), (1911579431401177, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP1487
  · exact FacP7.primeP3829729
  · exact FacP7.primeP5391209
  · exact FacP19.primeP1911579431401177

private theorem hprime_7943 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (50024661267803, 1), (36367083700375529513, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP17.primeP50024661267803
  · exact FacP22.primeP36367083700375529513

private theorem hprime_7944 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2741, 1), (28837, 1), (78832849, 1), (17171780518196069, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP53
  · exact FacP0.primeP2741
  · exact FacP2.primeP28837
  · exact FacP9.primeP78832849
  · exact FacP20.primeP17171780518196069

private theorem hprime_7945 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (20437268476478391282282068834081, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP89
  · exact FacP29.primeP20437268476478391282282068834081

private theorem hprime_7946 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (3068720119, 1), (11105361271, 1), (7624580963273, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP12.primeP3068720119
  · exact FacP13.primeP11105361271
  · exact FacP16.primeP7624580963273

private theorem hprime_7947 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2003, 1), (16619, 1), (40853, 1), (263628523, 1), (267011812367, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP2003
  · exact FacP1.primeP16619
  · exact FacP2.primeP40853
  · exact FacP10.primeP263628523
  · exact FacP15.primeP267011812367

private theorem hprime_7948 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3271, 1), (84528286133, 1), (226749364740733537, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP3271
  · exact FacP14.primeP84528286133
  · exact FacP20.primeP226749364740733537

private theorem hprime_7949 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (859, 1), (1373, 1), (11590508135090532977691319, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP859
  · exact FacP0.primeP1373
  · exact FacP26.primeP11590508135090532977691319

private theorem hprime_7950 : ∀ q e, (q, e) ∈ [(5, 1), (23, 1), (349410930394807384145454107899213, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP23
  · exact FacP29.primeP349410930394807384145454107899213

private theorem hprime_7951 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (307, 1), (88381284045856920581011479331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP67
  · exact FacP0.primeP307
  · exact FacP28.primeP88381284045856920581011479331

private theorem hprime_7952 : ∀ q e, (q, e) ∈ [(5, 1), (13, 2), (23, 1), (191, 1), (3701, 1), (4805804496193367584725331, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP191
  · exact FacP0.primeP3701
  · exact FacP26.primeP4805804496193367584725331

private theorem hprime_7953 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (17701169, 1), (41970703, 1), (2075502149597617687, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP17701169
  · exact FacP9.primeP41970703
  · exact FacP21.primeP2075502149597617687

private theorem hprime_7954 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (224261, 1), (8105748596717407877075747369, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP224261
  · exact FacP27.primeP8105748596717407877075747369

private theorem hprime_7955 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1817691943967659778657672366837359, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1817691943967659778657672366837359

private theorem hprime_7956 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (371387, 1), (4086503, 1), (8173132621, 1), (146518054289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP371387
  · exact FacP7.primeP4086503
  · exact FacP13.primeP8173132621
  · exact FacP14.primeP146518054289

private theorem hprime_7957 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (395321, 1), (7249550813, 1), (1485055708500029, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP61
  · exact FacP5.primeP395321
  · exact FacP12.primeP7249550813
  · exact FacP19.primeP1485055708500029

private theorem hprime_7958 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2399, 1), (5227, 1), (512567333, 1), (282735404628817951, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP2399
  · exact FacP0.primeP5227
  · exact FacP11.primeP512567333
  · exact FacP21.primeP282735404628817951

private theorem hprime_7959 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (20357, 1), (48271664983, 1), (80392936881305453, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP1.primeP20357
  · exact FacP14.primeP48271664983
  · exact FacP20.primeP80392936881305453

private theorem hprime_7960 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (313909, 1), (1452169, 1), (207613823, 1), (619278909583, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP4.primeP313909
  · exact FacP6.primeP1452169
  · exact FacP10.primeP207613823
  · exact FacP15.primeP619278909583

private theorem hprime_7961 : ∀ q e, (q, e) ∈ [(5, 1), (7, 3), (13, 1), (41, 1), (53, 1), (1094845573, 1), (825635494287236970737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP11.primeP1094845573
  · exact FacP23.primeP825635494287236970737

private theorem hprime_7962 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (162749929, 1), (330290800747, 1), (33780679896503, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP10.primeP162749929
  · exact FacP15.primeP330290800747
  · exact FacP17.primeP33780679896503

private theorem hprime_7963 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (18947, 1), (637543, 1), (54793884251, 1), (2742987301709, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP1.primeP18947
  · exact FacP5.primeP637543
  · exact FacP14.primeP54793884251
  · exact FacP16.primeP2742987301709

private theorem hprime_7964 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (5779, 1), (6983, 1), (86341, 1), (45107327, 1), (11551255058641, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP5779
  · exact FacP0.primeP6983
  · exact FacP3.primeP86341
  · exact FacP9.primeP45107327
  · exact FacP16.primeP11551255058641

private theorem hprime_7965 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (14675099, 1), (123703052904958613439313211, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP14675099
  · exact FacP26.primeP123703052904958613439313211

private theorem hprime_7966 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (776154221, 1), (2550089146250892480677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP131
  · exact FacP11.primeP776154221
  · exact FacP23.primeP2550089146250892480677

private theorem hprime_7967 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1457508112283207, 1), (6519045363375547, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP191
  · exact FacP19.primeP1457508112283207
  · exact FacP19.primeP6519045363375547

private theorem hprime_7968 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (431, 1), (11727923751782325111086653571, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP359
  · exact FacP0.primeP431
  · exact FacP27.primeP11727923751782325111086653571

private theorem hprime_7969 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (31, 1), (53, 1), (16453, 1), (201720187, 1), (54602990238731573, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP17
  · exact FacP0.primeP19
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP1.primeP16453
  · exact FacP10.primeP201720187
  · exact FacP20.primeP54602990238731573

private theorem hprime_7970 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (2081639275683967, 1), (20271799338253289, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP19.primeP2081639275683967
  · exact FacP20.primeP20271799338253289

private theorem hprime_7971 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (15957043, 1), (16244188555641698307061909, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP8.primeP15957043
  · exact FacP26.primeP16244188555641698307061909

private theorem hprime_7972 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (927149, 1), (242840218693, 1), (350381862181049, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP5.primeP927149
  · exact FacP14.primeP242840218693
  · exact FacP18.primeP350381862181049

private theorem hprime_7973 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (257, 1), (3842564194844333812049505121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP27.primeP3842564194844333812049505121

private theorem hprime_7974 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (6101, 1), (14856133, 1), (20014058451794001288233, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP6101
  · exact FacP8.primeP14856133
  · exact FacP24.primeP20014058451794001288233

private theorem hprime_7975 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (502973, 1), (3065067577351631058287958043, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP502973
  · exact FacP27.primeP3065067577351631058287958043

private theorem hprime_7976 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (3980549, 1), (455665065156531164390793041, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP7.primeP3980549
  · exact FacP27.primeP455665065156531164390793041

private theorem hprime_7977 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (53, 1), (1381, 1), (1949, 1), (96262806464141620503752033, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP1381
  · exact FacP0.primeP1949
  · exact FacP26.primeP96262806464141620503752033

private theorem hprime_7978 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (167, 1), (1456537903, 1), (34355948156668945777, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP31
  · exact FacP0.primeP53
  · exact FacP0.primeP167
  · exact FacP11.primeP1456537903
  · exact FacP22.primeP34355948156668945777

private theorem hprime_7979 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (2826367, 1), (641492342645032873679626217, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP6.primeP2826367
  · exact FacP27.primeP641492342645032873679626217

private theorem hprime_7980 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (691, 1), (6829, 1), (42899, 1), (51169, 1), (223121154250903, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP691
  · exact FacP0.primeP6829
  · exact FacP2.primeP42899
  · exact FacP2.primeP51169
  · exact FacP18.primeP223121154250903

private theorem hprime_7981 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (5717059, 1), (268635079, 1), (7813422093164249, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP151
  · exact FacP7.primeP5717059
  · exact FacP10.primeP268635079
  · exact FacP19.primeP7813422093164249

private theorem hprime_7982 : ∀ q e, (q, e) ∈ [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (86122296431, 1), (130672893774214236899, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP23
  · exact FacP0.primeP53
  · exact FacP14.primeP86122296431
  · exact FacP23.primeP130672893774214236899

private theorem hprime_7983 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (751, 1), (289559, 1), (318679, 1), (239837311005788011, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP751
  · exact FacP4.primeP289559
  · exact FacP4.primeP318679
  · exact FacP20.primeP239837311005788011

private theorem hprime_7984 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (21818150907956932556223189717683, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP29.primeP21818150907956932556223189717683

private theorem hprime_7985 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (101323, 1), (17872245012761728057086934493, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP3.primeP101323
  · exact FacP27.primeP17872245012761728057086934493

private theorem hprime_7986 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (937, 1), (2591, 1), (353705719, 1), (19344533448053887, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP109
  · exact FacP0.primeP937
  · exact FacP0.primeP2591
  · exact FacP10.primeP353705719
  · exact FacP20.primeP19344533448053887

private theorem hprime_7987 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (5659, 1), (1295168032404611603460494143, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP19
  · exact FacP0.primeP53
  · exact FacP0.primeP5659
  · exact FacP27.primeP1295168032404611603460494143

private theorem hprime_7988 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (30241, 1), (372067, 1), (9428411, 1), (205573279927919, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP83
  · exact FacP2.primeP30241
  · exact FacP4.primeP372067
  · exact FacP8.primeP9428411
  · exact FacP18.primeP205573279927919

private theorem hprime_7989 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1933, 1), (32288876956616968181438376737, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP29
  · exact FacP0.primeP53
  · exact FacP0.primeP1933
  · exact FacP28.primeP32288876956616968181438376737

private theorem hprime_7990 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (10867, 1), (163860833, 1), (23635636687953235843, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP43
  · exact FacP0.primeP53
  · exact FacP1.primeP10867
  · exact FacP10.primeP163860833
  · exact FacP22.primeP23635636687953235843

private theorem hprime_7991 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (263, 1), (26772398433157326727797683479, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP257
  · exact FacP0.primeP263
  · exact FacP28.primeP26772398433157326727797683479

private theorem hprime_7992 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (397, 1), (22741, 1), (496453, 1), (2709307838745610061, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP149
  · exact FacP0.primeP397
  · exact FacP1.primeP22741
  · exact FacP5.primeP496453
  · exact FacP21.primeP2709307838745610061

private theorem hprime_7993 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (443057, 1), (24466847, 1), (166887189471436927121, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP5.primeP443057
  · exact FacP8.primeP24466847
  · exact FacP23.primeP166887189471436927121

private theorem hprime_7994 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (23, 1), (41, 1), (271, 1), (329111, 1), (68275204088377079243677, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP23
  · exact FacP0.primeP41
  · exact FacP0.primeP271
  · exact FacP4.primeP329111
  · exact FacP24.primeP68275204088377079243677

private theorem hprime_7995 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1808795625923055117003088232460559, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP30.primeP1808795625923055117003088232460559

private theorem hprime_7996 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (1709, 1), (3361951, 1), (476203267675487376391, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP0.primeP661
  · exact FacP0.primeP1709
  · exact FacP7.primeP3361951
  · exact FacP23.primeP476203267675487376391

private theorem hprime_7997 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (1777, 1), (33688220213, 1), (56677136308496723, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP41
  · exact FacP0.primeP53
  · exact FacP0.primeP1777
  · exact FacP13.primeP33688220213
  · exact FacP20.primeP56677136308496723

private theorem hprime_7998 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (1875505961033, 1), (964174149634147039333, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP16.primeP1875505961033
  · exact FacP23.primeP964174149634147039333

private theorem hprime_7999 : ∀ q e, (q, e) ∈ [(5, 1), (7, 1), (13, 1), (53, 1), (205951, 1), (8779235188639477426764355439, 1)] → Nat.Prime q := by
  intro q e h
  simp only [List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at h
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact FacP0.primeP5
  · exact FacP0.primeP7
  · exact FacP0.primeP13
  · exact FacP0.primeP53
  · exact FacP4.primeP205951
  · exact FacP27.primeP8779235188639477426764355439

def facTablePart_19 : List BandCFacEntry := [
  { C := 3380195, D := 1824768, P := 1996565214181, Q := 1849216911360, lo := 1714775, hi := 3429547, k := 3935668583665, N0 := 45546054730965755951750145821747659535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (145284788372911070198089748869193, 1)], hprime := hprime_7600, heq := rfl },
  { C := 3380195, D := 1824768, P := 1996465234451, Q := 1849124309760, lo := 1715513, hi := 3431022, k := 3933779173415, N0 := 45541493317586016850313167927279181785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (337, 1), (1553, 1), (69761, 1), (263369, 1), (8539126672473517, 1)], hprime := hprime_7601, heq := rfl },
  { C := 3380195, D := 1824768, P := 1807143617723, Q := 1673773920000, lo := 17159093, hi := 34318182, k := 355991924015, N0 := 37313747802628287892376717690011275985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (305948821027, 1), (5057464251304154389657, 1)], hprime := hprime_7602, heq := rfl },
  { C := 3380195, D := 1824768, P := 1996385250667, Q := 1849050228480, lo := 1716103, hi := 3432204, k := 3932267645215, N0 := 45537844351346793836323331250556597985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1888361781104988340714216514640539, 1)], hprime := hprime_7603, heq := rfl },
  { C := 3380195, D := 1824768, P := 1996325262829, Q := 1848994667520, lo := 1716547, hi := 3433090, k := 3931133999065, N0 := 45535107722605041398340805365678442535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (60509, 1), (123702653615081, 1), (252266807080121, 1)], hprime := hprime_7604, heq := rfl },
  { C := 3380195, D := 1824768, P := 1996285270937, Q := 1848957626880, lo := 1716842, hi := 3433681, k := 3930378234965, N0 := 45533283349128475402785717453218616235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (61, 1), (109, 1), (9792359989939323048468508709, 1)], hprime := hprime_7605, heq := rfl },
  { C := 3380195, D := 1824768, P := 1807123621777, Q := 1673755399680, lo := 17177136, hi := 34354269, k := 355614041965, N0 := 37312922055726009975975485753849305235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1547290983028240098526870651206689, 1)], hprime := hprime_7606, heq := rfl },
  { C := 3380195, D := 1824768, P := 1996165295261, Q := 1848846504960, lo := 1717730, hi := 3435457, k := 3928110942665, N0 := 45527810447984868439000114567642068535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1887945695541566180344188868656109, 1)], hprime := hprime_7607, heq := rfl },
  { C := 3380195, D := 1824768, P := 1995965335801, Q := 1848661301760, lo := 1719212, hi := 3438421, k := 3924332122165, N0 := 45518689677032493575622979264357593035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (320135899, 1), (516801212087, 1), (11408921309293, 1)], hprime := hprime_7608, heq := rfl },
  { C := 3380195, D := 1824768, P := 1995805368233, Q := 1848513139200, lo := 1720399, hi := 3440796, k := 3921309065765, N0 := 45511393718128866753560253577138806235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1009823057, 1), (1868906551562456140979177, 1)], hprime := hprime_7609, heq := rfl },
  { C := 3380195, D := 1824768, P := 1995625404719, Q := 1848346456320, lo := 1721737, hi := 3443472, k := 3917908127315, N0 := 45503186463336701714168606144139514285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (241, 1), (307, 1), (907, 1), (1742740183, 1), (16134636806484697, 1)], hprime := hprime_7610, heq := rfl },
  { C := 3380195, D := 1824768, P := 1995605408773, Q := 1848327936000, lo := 1721886, hi := 3443769, k := 3917530245265, N0 := 45502274591822174561780574662376314735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5879, 1), (187009, 1), (1716247322032167389018899, 1)], hprime := hprime_7611, heq := rfl },
  { C := 3380195, D := 1824768, P := 1995425445259, Q := 1848161253120, lo := 1723227, hi := 3446451, k := 3914129306815, N0 := 45494068159352850858187655423638014785, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (1559, 1), (465551, 1), (11989132889, 1), (999094621027, 1)], hprime := hprime_7612, heq := rfl },
  { C := 3380195, D := 1824768, P := 1995265477691, Q := 1848013090560, lo := 1724421, hi := 3448838, k := 3911106250415, N0 := 45486774174024043242041877402645608785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (521, 1), (12239, 1), (57977, 1), (392477823835275749561, 1)], hprime := hprime_7613, heq := rfl },
  { C := 3380195, D := 1824768, P := 1995185493907, Q := 1847939009280, lo := 1725018, hi := 3450033, k := 3909594722215, N0 := 45483127400645730456848649243952336985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (702589, 1), (2109577, 1), (5978461, 1), (212851602549683, 1)], hprime := hprime_7614, heq := rfl },
  { C := 3380195, D := 1824768, P := 1994825566879, Q := 1847605643520, lo := 1727713, hi := 3455423, k := 3902792845315, N0 := 45466718729553573862236324557206796285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1885412346239003684936194259058959, 1)], hprime := hprime_7615, heq := rfl },
  { C := 3380195, D := 1824768, P := 1994605611473, Q := 1847401920000, lo := 1729364, hi := 3458725, k := 3898636142765, N0 := 45456692665669402532860983326247057235, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (971, 1), (2445899, 1), (41773341613445258061139, 1)], hprime := hprime_7616, heq := rfl },
  { C := 3380195, D := 1824768, P := 1994585615527, Q := 1847383399680, lo := 1729514, hi := 3459026, k := 3898258260715, N0 := 45455781260137818804092231154565086485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (151, 1), (8707, 1), (442823, 1), (462517488409277855707, 1)], hprime := hprime_7617, heq := rfl },
  { C := 3380195, D := 1824768, P := 1994485635797, Q := 1847290798080, lo := 1730266, hi := 3460530, k := 3896368850465, N0 := 45451224369533707049548258328532064735, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (2493401, 1), (4472800075611100019105381, 1)], hprime := hprime_7618, heq := rfl },
  { C := 3380195, D := 1824768, P := 1994465639851, Q := 1847272277760, lo := 1730417, hi := 3460831, k := 3895990968415, N0 := 45450313018823646076499421369800826785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (14979889, 1), (2062581803635123165077671, 1)], hprime := hprime_7619, heq := rfl },
  { C := 3380195, D := 1824768, P := 1994425647959, Q := 1847235237120, lo := 1730718, hi := 3461433, k := 3895235204315, N0 := 45448490344814285508261705058813717285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2677783, 1), (24525323, 1), (28697368849130300051, 1)], hprime := hprime_7620, heq := rfl },
  { C := 3380195, D := 1824768, P := 1994165700661, Q := 1846994472960, lo := 1732678, hi := 3465352, k := 3890322737665, N0 := 45436643854603186595165171247846913535, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (3499, 1), (323591, 1), (27569041, 1), (374913489608201, 1)], hprime := hprime_7621, heq := rfl },
  { C := 3380195, D := 1824768, P := 1994125708769, Q := 1846957432320, lo := 1732979, hi := 3465956, k := 3889566973565, N0 := 45434821454701439805527031001613468035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1127995777, 1), (1670298479433103213829617, 1)], hprime := hprime_7622, heq := rfl },
  { C := 3380195, D := 1824768, P := 1994065720931, Q := 1846901871360, lo := 1733433, hi := 3466862, k := 3888433327415, N0 := 45432087923375723065719714648451715785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11093, 1), (45247, 1), (313337362477, 1), (11979106993277, 1)], hprime := hprime_7623, heq := rfl },
  { C := 3380195, D := 1824768, P := 1806943658263, Q := 1673588716800, lo := 17341270, hi := 34682537, k := 352213103515, N0 := 37305490744766929396263762425522064485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (22501, 1), (6756429468599, 1), (10175749892954461, 1)], hprime := hprime_7624, heq := rfl },
  { C := 3380195, D := 1824768, P := 1993885757417, Q := 1846735188480, lo := 1734793, hi := 3469584, k := 3885032388965, N0 := 45423887822792277647777002505523054235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (11903856409, 1), (172559955940853789213, 1)], hprime := hprime_7625, heq := rfl },
  { C := 3380195, D := 1824768, P := 1993765781741, Q := 1846624066560, lo := 1735702, hi := 3471401, k := 3882765096665, N0 := 45418421500231401370381225174034442535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1390384591, 1), (1354596110002313657621299, 1)], hprime := hprime_7626, heq := rfl },
  { C := 3380195, D := 1824768, P := 1993705793903, Q := 1846568505600, lo := 1736157, hi := 3472310, k := 3881631450515, N0 := 45415688462299389432053145737429285485, pe := [(5, 1), (7, 1), (13, 2), (17, 1), (23, 1), (29, 1), (53, 1), (7001, 1), (1824905796257996761177177, 1)], hprime := hprime_7627, heq := rfl },
  { C := 3380195, D := 1824768, P := 1993625810119, Q := 1846494424320, lo := 1736763, hi := 3473524, k := 3880119922315, N0 := 45412044539640259944295508652174119285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (1447, 1), (4608319, 1), (4215003315650733149189, 1)], hprime := hprime_7628, heq := rfl },
  { C := 3380195, D := 1824768, P := 1993585818227, Q := 1846457383680, lo := 1737067, hi := 3474131, k := 3879364158215, N0 := 45410222633132217956136605322497268985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (61483, 1), (410955527893, 1), (88828949695379, 1)], hprime := hprime_7629, heq := rfl },
  { C := 3380195, D := 1824768, P := 1993385858767, Q := 1846272180480, lo := 1738586, hi := 3477169, k := 3875585337715, N0 := 45401113648807235572541240803620345485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (661, 1), (98215443527645266834357651231, 1)], hprime := hprime_7630, heq := rfl },
  { C := 3380195, D := 1824768, P := 1993325870929, Q := 1846216619520, lo := 1739042, hi := 3478082, k := 3874451691565, N0 := 45398381131679689813552355890047150035, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (9181421, 1), (12684150679, 1), (43572040277681, 1)], hprime := hprime_7631, heq := rfl },
  { C := 3380195, D := 1824768, P := 1790147063623, Q := 1658031648000, lo := 173919712, hi := 347839422, k := 34792181515, N0 := 36615159765016781057730690777029898485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (419, 1), (156592339728497, 1), (379366777970993, 1)], hprime := hprime_7632, heq := rfl },
  { C := 3380195, D := 1824768, P := 1993165903361, Q := 1846068456960, lo := 1740261, hi := 3480518, k := 3871428635165, N0 := 45391094821364067998194707682157336035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (55300048861, 1), (148635447260955137761, 1)], hprime := hprime_7633, heq := rfl },
  { C := 3380195, D := 1824768, P := 1993025931739, Q := 1845938814720, lo := 1741328, hi := 3482654, k := 3868783460815, N0 := 45384719779526223022306023613572660785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (41, 1), (53, 1), (2448244879, 1), (1102896501733270749293, 1)], hprime := hprime_7634, heq := rfl },
  { C := 3380195, D := 1824768, P := 1992965943901, Q := 1845883253760, lo := 1741786, hi := 3483570, k := 3867649814665, N0 := 45381987755792382064796375616556060535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (113, 1), (1877, 1), (7331, 1), (18064065932686577714017, 1)], hprime := hprime_7635, heq := rfl },
  { C := 3380195, D := 1824768, P := 1992805976333, Q := 1845735091200, lo := 1743009, hi := 3486015, k := 3864626758265, N0 := 45374702761193306386716692519483833735, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (183439, 1), (635563, 1), (556516760447851868813, 1)], hprime := hprime_7636, heq := rfl },
  { C := 3380195, D := 1824768, P := 1992725992549, Q := 1845661009920, lo := 1743621, hi := 3487239, k := 3863115230065, N0 := 45371060483179859570556511822750651535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (919, 1), (2047274856725915000170632865811, 1)], hprime := hprime_7637, heq := rfl },
  { C := 3380195, D := 1824768, P := 1992486041197, Q := 1845438766080, lo := 1745460, hi := 3490916, k := 3858580645465, N0 := 45360134526283883213594613139762829735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (7993962718459, 1), (33614519613455001953, 1)], hprime := hprime_7638, heq := rfl },
  { C := 3380195, D := 1824768, P := 1992266085791, Q := 1845235042560, lo := 1747149, hi := 3494295, k := 3854423942915, N0 := 45350120221616342986141085086735276285, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (157, 1), (226003754750227980302696641679, 1)], hprime := hprime_7639, heq := rfl },
  { C := 3380195, D := 1824768, P := 76071356171, Q := 70457221120, lo := 1747265, hi := 3494528, k := 147164966975, N0 := 66118969477278720622393137616703425, pe := [(5, 2), (13, 1), (23, 1), (2309, 1), (15091, 1), (253847521291615256281477, 1)], hprime := hprime_7640, heq := rfl },
  { C := 3380195, D := 1824768, P := 1992206097953, Q := 1845179481600, lo := 1747611, hi := 3495218, k := 3853290296765, N0 := 45347389239491434387309826135782599235, pe := [(5, 1), (7, 2), (13, 1), (41, 1), (53, 1), (277, 1), (593, 1), (1483697, 1), (26884591673248951091, 1)], hprime := hprime_7641, heq := rfl },
  { C := 3380195, D := 1824768, P := 1992066126331, Q := 1845049839360, lo := 1748688, hi := 3497373, k := 3850645122415, N0 := 45341017267658863731736393992438960785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (863, 1), (55976677307219, 1), (794309948288903, 1)], hprime := hprime_7642, heq := rfl },
  { C := 3380195, D := 1824768, P := 1991706199303, Q := 1844716473600, lo := 1751466, hi := 3502929, k := 3843843245515, N0 := 45324634253039356814044388966636370485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (2599585589, 1), (23322828962051828640421, 1)], hprime := hprime_7643, heq := rfl },
  { C := 3380195, D := 1824768, P := 1991666207411, Q := 1844679432960, lo := 1751775, hi := 3503548, k := 3843087481415, N0 := 45322814100820043008922772451382969785, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (110555583175763298432566434002227, 1)], hprime := hprime_7644, heq := rfl },
  { C := 3380195, D := 1824768, P := 1991526235789, Q := 1844549790720, lo := 1752859, hi := 3505714, k := 3840442307065, N0 := 45316443855865439158526669515987414535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (89, 1), (15206903, 1), (16728603238251049794769, 1)], hprime := hprime_7645, heq := rfl },
  { C := 3380195, D := 1824768, P := 1991406260113, Q := 1844438668800, lo := 1753789, hi := 3507574, k := 3838175014765, N0 := 45310984002244248056080887312685273235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (61, 1), (107735390416933, 1), (12430831126897111, 1)], hprime := hprime_7646, heq := rfl },
  { C := 3380195, D := 1824768, P := 3243774983, Q := 3004381440, lo := 1755924, hi := 3511844, k := 6244350155, N0 := 120222345725283786038206865000245, pe := [(5, 1), (17, 1), (23, 1), (2246273, 1), (8553143, 1), (3200738293241201, 1)], hprime := hprime_7647, heq := rfl },
  { C := 3380195, D := 1824768, P := 1991126316869, Q := 1844179384320, lo := 1755962, hi := 3511922, k := 3832884666065, N0 := 45298245622963666450505417140497375535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131, 1), (5881, 1), (1460071, 1), (1119275033, 1), (1491972607633, 1)], hprime := hprime_7648, heq := rfl },
  { C := 3380195, D := 1824768, P := 1991106320923, Q := 1844160864000, lo := 1756118, hi := 3512233, k := 3832506784015, N0 := 45297335807256242637614206144386655985, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (263, 1), (5591, 1), (54361385087, 1), (139047419715661, 1)], hprime := hprime_7649, heq := rfl },
  { C := 3380195, D := 1824768, P := 1990686406057, Q := 1843771937280, lo := 1759390, hi := 3518778, k := 3824571260965, N0 := 45278231788028968662115510924664758235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (2251, 1), (7549, 1), (31391303, 1), (18428694117112607, 1)], hprime := hprime_7650, heq := rfl },
  { C := 3380195, D := 1824768, P := 1990626418219, Q := 1843716376320, lo := 1759859, hi := 3519715, k := 3823437614815, N0 := 45275502971354208914220902885266026785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (381529823047, 1), (4920933841255072600397, 1)], hprime := hprime_7651, heq := rfl },
  { C := 3380195, D := 1824768, P := 1990406462813, Q := 1843512652800, lo := 1761580, hi := 3523156, k := 3819280912265, N0 := 45265498013756298537012918640338415735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (331, 1), (287865863, 1), (86783271761269503019, 1)], hprime := hprime_7652, heq := rfl },
  { C := 3380195, D := 1824768, P := 1806643719073, Q := 1673310912000, lo := 17621985, hi := 35243967, k := 346544872765, N0 := 37293106871147477768341679933498647235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1546469287627927753196835162077489, 1)], hprime := hprime_7653, heq := rfl },
  { C := 3380195, D := 1824768, P := 1990086527677, Q := 1843216327680, lo := 1764089, hi := 3528175, k := 3813234799465, N0 := 45250947321734157194263707404851907735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1699063, 1), (23003831, 1), (44280737, 1), (1084216264349, 1)], hprime := hprime_7654, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989986547947, Q := 1843123726080, lo := 1764875, hi := 3529747, k := 3811345389215, N0 := 45246400710165562137203837007081285985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10427, 1), (179944011326619020478298356257, 1)], hprime := hprime_7655, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989966552001, Q := 1843105205760, lo := 1765032, hi := 3530062, k := 3810967507165, N0 := 45245491415262604503651820534002528035, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (115665762151, 1), (136312680490411931761, 1)], hprime := hprime_7656, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989926560109, Q := 1843068165120, lo := 1765347, hi := 3530691, k := 3810211743065, N0 := 45243672852867450614407745194320378535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (12591698573214602461195514556041, 1)], hprime := hprime_7657, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989806584433, Q := 1842957043200, lo := 1766292, hi := 3532580, k := 3807944450765, N0 := 45238217384968079969555180027076861235, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (107, 1), (1348624629943659909302766683279, 1)], hprime := hprime_7658, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989566633081, Q := 1842734799360, lo := 1768184, hi := 3536365, k := 3803409866165, N0 := 45227307435956748282808523525703017035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (27773, 1), (36193935987247, 1), (81119828312293, 1)], hprime := hprime_7659, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989366673621, Q := 1842549596160, lo := 1769765, hi := 3539526, k := 3799631045665, N0 := 45218216816841889065384755345321581535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6888369881, 1), (272213529436728574850989, 1)], hprime := hprime_7660, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989306685783, Q := 1842494035200, lo := 1770240, hi := 3540476, k := 3798497399515, N0 := 45215489809277380256247349333297032485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1487, 1), (1260924272976268590169954501897, 1)], hprime := hprime_7661, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989266693891, Q := 1842456994560, lo := 1770556, hi := 3541109, k := 3797741635415, N0 := 45213671849918976679922341336072943785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (17002310473, 1), (15753480847846804597069, 1)], hprime := hprime_7662, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989186710107, Q := 1842382913280, lo := 1771190, hi := 3542377, k := 3796230107215, N0 := 45210036040845215038712155767526231985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (38513903047, 1), (291483236468473005211, 1)], hprime := hprime_7663, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989126722269, Q := 1842327352320, lo := 1771666, hi := 3543328, k := 3795096461065, N0 := 45207309279977558630314368213779980535, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (157, 1), (206047, 1), (22384619, 1), (52833533544996541, 1)], hprime := hprime_7664, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989026742539, Q := 1842234750720, lo := 1772459, hi := 3544915, k := 3793207050815, N0 := 45202764861269873802051106334038670785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (282913, 1), (615919, 1), (827480704506388488169, 1)], hprime := hprime_7665, heq := rfl },
  { C := 3380195, D := 1824768, P := 1989006746593, Q := 1842216230400, lo := 1772618, hi := 3545233, k := 3792829168765, N0 := 45201856004939098214258411564565775235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (18498008423189, 1), (172625888580570023, 1)], hprime := hprime_7666, heq := rfl },
  { C := 3380195, D := 1824768, P := 1988966754701, Q := 1842179189760, lo := 1772935, hi := 3545868, k := 3792073404665, N0 := 45200038319688308416532979632095350535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (4638600847, 1), (6624219255729731163727, 1)], hprime := hprime_7667, heq := rfl },
  { C := 3380195, D := 1824768, P := 1988886770917, Q := 1842105108480, lo := 1773571, hi := 3547139, k := 3790561876465, N0 := 45196403058829774332521946193055966735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17513389248630763, 1), (107015431370241503, 1)], hprime := hprime_7668, heq := rfl },
  { C := 3380195, D := 1824768, P := 1988606827673, Q := 1841845824000, lo := 1775800, hi := 3551597, k := 3785271527765, N0 := 45183680797076882908601548628383512235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (31, 1), (53, 1), (15901, 1), (28039943, 1), (7974108882460287349, 1)], hprime := hprime_7669, heq := rfl },
  { C := 3380195, D := 1824768, P := 1988586831727, Q := 1841827303680, lo := 1775959, hi := 3551916, k := 3784893645715, N0 := 45182772132621436965828557104238181485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (229, 1), (569, 1), (2053, 1), (7004044692505519077830863, 1)], hprime := hprime_7670, heq := rfl },
  { C := 3380195, D := 1824768, P := 1988186912807, Q := 1841456897280, lo := 1779155, hi := 3558306, k := 3777336004715, N0 := 45164600762265814560565759074607214485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (1493, 1), (5839, 1), (9340815421866590378031859, 1)], hprime := hprime_7671, heq := rfl },
  { C := 3380195, D := 1824768, P := 1988106929023, Q := 1841382816000, lo := 1779795, hi := 3559588, k := 3775824476515, N0 := 45160966926766872125272521172286883485, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (109, 1), (50724449, 1), (53563186409, 1), (154234620091, 1)], hprime := hprime_7672, heq := rfl },
  { C := 3380195, D := 1824768, P := 1988006949293, Q := 1841290214400, lo := 1780597, hi := 3561191, k := 3773935066265, N0 := 45156424837973904415105655842951717735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (267506441384875474157197096312027, 1)], hprime := hprime_7673, heq := rfl },
  { C := 3380195, D := 1824768, P := 1987986953347, Q := 1841271694080, lo := 1780757, hi := 3561511, k := 3773557184215, N0 := 45155516447626072250932240383560050985, pe := [(5, 1), (7, 1), (13, 2), (31, 1), (53, 1), (1051, 1), (19843, 1), (572597, 1), (112092193, 1), (3471235021, 1)], hprime := hprime_7674, heq := rfl },
  { C := 3380195, D := 1824768, P := 1987926965509, Q := 1841216133120, lo := 1781239, hi := 3562474, k := 3772423538065, N0 := 45152791331404098514131909218335783535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (43, 1), (53, 1), (5801, 1), (13487, 1), (16091, 1), (36231557, 1), (56155423231, 1)], hprime := hprime_7675, heq := rfl },
  { C := 3380195, D := 1824768, P := 1987886973617, Q := 1841179092480, lo := 1781560, hi := 3563116, k := 3771667773965, N0 := 45150974632940718319364951118978549235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4261, 1), (37537729417, 1), (11705779242060435397, 1)], hprime := hprime_7676, heq := rfl },
  { C := 3380195, D := 1824768, P := 1987866977671, Q := 1841160572160, lo := 1781720, hi := 3563438, k := 3771289891915, N0 := 45150066297414408910911450872537615285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (97800701963, 1), (2734834904586652601299, 1)], hprime := hprime_7677, heq := rfl },
  { C := 3380195, D := 1824768, P := 1987826985779, Q := 1841123531520, lo := 1782042, hi := 3564080, k := 3770534127815, N0 := 45148249653772551471864407986131113785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18483019, 1), (101293305029532966927074761, 1)], hprime := hprime_7678, heq := rfl },
  { C := 3380195, D := 1824768, P := 1987766997941, Q := 1841067970560, lo := 1782524, hi := 3565044, k := 3769400481665, N0 := 45145524756836668757943737672709777535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (83, 1), (36229, 1), (938257, 1), (34470613, 1), (1013137940453, 1)], hprime := hprime_7679, heq := rfl },
  { C := 3380195, D := 1824768, P := 1987707010103, Q := 1841012409600, lo := 1783006, hi := 3566009, k := 3768266835515, N0 := 45142799942133070177602940178714540485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (331697, 1), (31992157, 1), (176407140409469569091, 1)], hprime := hprime_7680, heq := rfl },
  { C := 3380195, D := 1824768, P := 1806423763667, Q := 1673107188480, lo := 17833750, hi := 35667497, k := 342388170215, N0 := 37284026670406172252523465348007272985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (23509, 1), (710791, 1), (92525079639468480241681, 1)], hprime := hprime_7681, heq := rfl },
  { C := 3380195, D := 1824768, P := 1987287095237, Q := 1840623482880, lo := 1786391, hi := 3572780, k := 3760331312465, N0 := 45123728541711835855453796664678658735, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (18743, 1), (803687, 1), (3029757060818622425069, 1)], hprime := hprime_7682, heq := rfl },
  { C := 3380195, D := 1824768, P := 1987207111453, Q := 1840549401600, lo := 1787038, hi := 3574073, k := 3758819784265, N0 := 45120096350858576091758015150880311735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (113, 1), (958482689, 1), (1328852209264495247729, 1)], hprime := hprime_7683, heq := rfl },
  { C := 3380195, D := 1824768, P := 1986927168209, Q := 1840290117120, lo := 1789304, hi := 3578606, k := 3753529435565, N0 := 45107384834124144788940999324551486035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (40577, 1), (168158979311, 1), (4091528516786341, 1)], hprime := hprime_7684, heq := rfl },
  { C := 3380195, D := 1824768, P := 1986787196587, Q := 1840160474880, lo := 1790440, hi := 3580877, k := 3750884261215, N0 := 45101029747320582895101452770033549985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (193, 1), (9690403979059876712321132391323, 1)], hprime := hprime_7685, heq := rfl },
  { C := 3380195, D := 1824768, P := 1986607233073, Q := 1839993792000, lo := 1791903, hi := 3583802, k := 3747483322765, N0 := 45092859579288562100232446898204997235, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (229, 1), (439, 1), (10760733311, 1), (246933834330779347, 1)], hprime := hprime_7686, heq := rfl },
  { C := 3380195, D := 1824768, P := 1986487257397, Q := 1839882670080, lo := 1792879, hi := 3585755, k := 3745216030465, N0 := 45087413211761968904885807080783124735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1307, 1), (605497, 1), (2362547069450824651496791, 1)], hprime := hprime_7687, heq := rfl },
  { C := 3380195, D := 1824768, P := 1986327289829, Q := 1839734507520, lo := 1794183, hi := 3588363, k := 3742192974065, N0 := 45080151900060723697809495978427467535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1117, 1), (743731, 1), (321463010351142475098181, 1)], hprime := hprime_7688, heq := rfl },
  { C := 3380195, D := 1824768, P := 1806303787991, Q := 1672996066560, lo := 17951440, hi := 35902877, k := 340120877915, N0 := 37279074299621130849332809429638661285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1549, 1), (7789, 1), (75577, 1), (79466753, 1), (21333868547399, 1)], hprime := hprime_7689, heq := rfl },
  { C := 3380195, D := 1824768, P := 1986187318207, Q := 1839604865280, lo := 1795326, hi := 3590648, k := 3739547799715, N0 := 45073798732010458254166981877185179485, pe := [(5, 1), (7, 4), (13, 1), (53, 1), (89, 1), (113, 1), (3900907, 1), (2613325243, 1), (53151468089, 1)], hprime := hprime_7690, heq := rfl },
  { C := 3380195, D := 1824768, P := 1986067342531, Q := 1839493743360, lo := 1796306, hi := 3592610, k := 3737280507415, N0 := 45068353515735842928938561531728695785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (3364243, 1), (3866171, 1), (511339908951375563, 1)], hprime := hprime_7691, heq := rfl },
  { C := 3380195, D := 1824768, P := 1986007354693, Q := 1839438182400, lo := 1796797, hi := 3593591, k := 3736146861265, N0 := 45065631030946961466694160588139602735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (569, 1), (571, 1), (3527, 1), (18691173637, 1), (87250471804589, 1)], hprime := hprime_7692, heq := rfl },
  { C := 3380195, D := 1824768, P := 1985967362801, Q := 1839401141760, lo := 1797124, hi := 3594246, k := 3735391097165, N0 := 45063816086772309454964489303205818035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (64699559, 1), (984676384187, 1), (29332282351573, 1)], hprime := hprime_7693, heq := rfl },
  { C := 3380195, D := 1824768, P := 1985827391179, Q := 1839271499520, lo := 1798271, hi := 3596539, k := 3732745922815, N0 := 45057464069974021881440194673928918785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1868441387931744635348961006590459, 1)], hprime := hprime_7694, heq := rfl },
  { C := 3380195, D := 1824768, P := 1985727411449, Q := 1839178897920, lo := 1799091, hi := 3598180, k := 3730856512565, N0 := 45052927189225715964665274574913369035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (499, 1), (3743994494419127781972011580691, 1)], hprime := hprime_7695, heq := rfl },
  { C := 3380195, D := 1824768, P := 1985587439827, Q := 1839049255680, lo := 1800241, hi := 3600479, k := 3728211338215, N0 := 45046575939928746971219792926946728985, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (2572033, 1), (16203113789, 1), (23068890095129, 1)], hprime := hprime_7696, heq := rfl },
  { C := 3380195, D := 1824768, P := 1985527451989, Q := 1838993694720, lo := 1800734, hi := 3601465, k := 3727077692065, N0 := 45043854112998138577614374538766429535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (151, 1), (3301, 1), (8251370993, 1), (4244396166592709, 1)], hprime := hprime_7697, heq := rfl },
  { C := 3380195, D := 1824768, P := 1985487460097, Q := 1838956654080, lo := 1801063, hi := 3602123, k := 3726321927965, N0 := 45042039607395668611644024957438507235, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (9241, 1), (2674388996303, 1), (568244961965771, 1)], hprime := hprime_7698, heq := rfl },
  { C := 3380195, D := 1824768, P := 1985307496583, Q := 1838789971200, lo := 1802545, hi := 3605087, k := 3722920989515, N0 := 45033874784462116499466752348306402485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (9649, 1), (92009, 1), (5123487007, 1), (6730447771877, 1)], hprime := hprime_7699, heq := rfl },
  { C := 3380195, D := 1824768, P := 1985127533069, Q := 1838623288320, lo := 1804029, hi := 3608056, k := 3719520051065, N0 := 45025710701619121589508335114009190535, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (257, 1), (9770077588577, 1), (57200367894578737, 1)], hprime := hprime_7700, heq := rfl },
  { C := 3380195, D := 1824768, P := 1984927573609, Q := 1838438085120, lo := 1805682, hi := 3611361, k := 3715741230565, N0 := 45016640366467681988453195725398891035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (16427, 1), (2711944453, 1), (89345755192607731, 1)], hprime := hprime_7701, heq := rfl },
  { C := 3380195, D := 1824768, P := 1984887581717, Q := 1838401044480, lo := 1806013, hi := 3612023, k := 3714985466465, N0 := 45014826409080439579681998273578296735, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (83, 1), (1381, 1), (17359, 1), (30262872317176286602667, 1)], hprime := hprime_7702, heq := rfl },
  { C := 3380195, D := 1824768, P := 1984627634419, Q := 1838160280320, lo := 1808168, hi := 3616332, k := 3710072999815, N0 := 45003036576913108703117837047193841785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1069, 1), (57899, 1), (24373669, 1), (1237043225804306281, 1)], hprime := hprime_7703, heq := rfl },
  { C := 3380195, D := 1824768, P := 1984507658743, Q := 1838049158400, lo := 1809164, hi := 3618325, k := 3707805707515, N0 := 44997595636717268324042803311894516485, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1211170929823, 1), (9569091953280204313, 1)], hprime := hprime_7704, heq := rfl },
  { C := 3380195, D := 1824768, P := 1984387683067, Q := 1837938036480, lo := 1810161, hi := 3620320, k := 3705538415215, N0 := 44992155025450564479287260854299587985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4337, 1), (275131793597, 1), (1563577195324972151, 1)], hprime := hprime_7705, heq := rfl },
  { C := 3380195, D := 1824768, P := 1984287703337, Q := 1837845434880, lo := 1810994, hi := 3621984, k := 3703649004965, N0 := 44987621433993623905707253532328006235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (888143, 1), (2100500883166134030566757623, 1)], hprime := hprime_7706, heq := rfl },
  { C := 3380195, D := 1824768, P := 1984227715499, Q := 1837789873920, lo := 1811493, hi := 3622984, k := 3702515358815, N0 := 44984901388762505072999079565046522785, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (618643, 1), (42698609, 1), (1441217729734924793, 1)], hprime := hprime_7707, heq := rfl },
  { C := 3380195, D := 1824768, P := 1984207719553, Q := 1837771353600, lo := 1811660, hi := 3623317, k := 3702137476765, N0 := 44983994725292639714002993313602939235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (5639, 1), (228953, 1), (2916841, 1), (3324476718229963, 1)], hprime := hprime_7708, heq := rfl },
  { C := 3380195, D := 1824768, P := 60904243637, Q := 56409454080, lo := 1812465, hi := 3624928, k := 113584737665, N0 := 42381747315577949269797549770961535, pe := [(5, 1), (7, 1), (23, 1), (7131583, 1), (325941607633, 1), (22649427715933, 1)], hprime := hprime_7709, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983987764147, Q := 1837567630080, lo := 1813495, hi := 3626988, k := 3697980774215, N0 := 44974022030160871077965111890181580985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6995497, 1), (266597386327535222576444587, 1)], hprime := hprime_7710, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983967768201, Q := 1837549109760, lo := 1813662, hi := 3627322, k := 3697602892165, N0 := 44973115476334051230408856064639463035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (149, 1), (658757902973807599776106030039, 1)], hprime := hprime_7711, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983867788471, Q := 1837456508160, lo := 1814498, hi := 3628993, k := 3695713481915, N0 := 44968582844253758881927364969305705285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (4920199641915224693673439764421, 1)], hprime := hprime_7712, heq := rfl },
  { C := 3380195, D := 1824768, P := 1806103828531, Q := 1672810863360, lo := 18151116, hi := 36302229, k := 336342057415, N0 := 37270821079266365253613919071700745785, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (167, 1), (151708418255311, 1), (1487892949883027, 1)], hprime := hprime_7713, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983727816849, Q := 1837326865920, lo := 1815670, hi := 3631336, k := 3693068307565, N0 := 44962237543092008884092683926493574035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61043, 1), (118967, 1), (178793, 1), (1435977908601701173, 1)], hprime := hprime_7714, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983687824957, Q := 1837289825280, lo := 1816005, hi := 3632007, k := 3692312543465, N0 := 44960424682135221589719790733687635735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1864417361896546613714277036437389, 1)], hprime := hprime_7715, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983567849281, Q := 1837178703360, lo := 1817011, hi := 3634018, k := 3690045251165, N0 := 44954986318550950729480772007072752035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (337, 1), (425517426163058372096770501189, 1)], hprime := hprime_7716, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983507861443, Q := 1837123142400, lo := 1817514, hi := 3635025, k := 3688911605015, N0 := 44952267260107241499731071872904458985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2988927523, 1), (36685971922804261964129, 1)], hprime := hprime_7717, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983367889821, Q := 1836993500160, lo := 1818690, hi := 3637377, k := 3686266430665, N0 := 44945923110197469372014610302057716535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1841057, 1), (1012361926439289751591794637, 1)], hprime := hprime_7718, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983087946577, Q := 1836734215680, lo := 1821047, hi := 3642090, k := 3680976081965, N0 := 44933236153505232631719609877657185235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (10853, 1), (2277307, 1), (417629297, 1), (1080940078241, 1)], hprime := hprime_7719, heq := rfl },
  { C := 3380195, D := 1824768, P := 1983067950631, Q := 1836715695360, lo := 1821215, hi := 3642428, k := 3680598199915, N0 := 44932330010839833452062718149245563285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5839, 1), (319104698239868665022052756281, 1)], hprime := hprime_7720, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982967970901, Q := 1836623093760, lo := 1822059, hi := 3644115, k := 3678708789665, N0 := 44927799434566644443078047539564285535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (246611, 1), (2383943, 1), (4918050311, 1), (92051010929, 1)], hprime := hprime_7721, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982827999279, Q := 1836493451520, lo := 1823241, hi := 3646479, k := 3676063615315, N0 := 44921457011534839120538915176665626285, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (19, 1), (53, 1), (153757, 1), (33508471, 1), (159910321831174777, 1)], hprime := hprime_7722, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982728019549, Q := 1836400849920, lo := 1824087, hi := 3648171, k := 3674174205065, N0 := 44916926983476877668753396696491676535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (524969329, 1), (66944202078189733305257, 1)], hprime := hprime_7723, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982608043873, Q := 1836289728000, lo := 1825103, hi := 3650202, k := 3671906912765, N0 := 44911491251325699083070308191511967235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4007, 1), (47207, 1), (9845651631726249813024961, 1)], hprime := hprime_7724, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982408084413, Q := 1836104524800, lo := 1826799, hi := 3653594, k := 3668128092265, N0 := 44902432428694038183197363522555555735, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (8580702954390786502692525260117, 1)], hprime := hprime_7725, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982368092521, Q := 1836067484160, lo := 1827138, hi := 3654273, k := 3667372328165, N0 := 44900620773810751514662605014665739035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (41, 1), (53, 1), (1567, 1), (83339, 1), (6478647359, 1), (1850894230543, 1)], hprime := hprime_7726, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982188129007, Q := 1835900801280, lo := 1828668, hi := 3657333, k := 3663971389715, N0 := 44892468779113524240945492236005109485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (12028897, 1), (38458181, 1), (4024126994024687027, 1)], hprime := hprime_7727, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982168133061, Q := 1835882280960, lo := 1828838, hi := 3657674, k := 3663593507665, N0 := 44891563047609545729187964604723983535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10729, 1), (2597609617, 1), (66795058111332607613, 1)], hprime := hprime_7728, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982108145223, Q := 1835826720000, lo := 1829349, hi := 3658695, k := 3662459861515, N0 := 44888845907919132949635296923831338485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (33766319, 1), (1900944584210347057710989, 1)], hprime := hprime_7729, heq := rfl },
  { C := 3380195, D := 1824768, P := 1982008165493, Q := 1835734118400, lo := 1830201, hi := 3660399, k := 3660570451265, N0 := 44884317524506854169447234832179372735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (701, 1), (2521633769, 1), (80996075718191628037, 1)], hprime := hprime_7730, heq := rfl },
  { C := 3380195, D := 1824768, P := 1981828201979, Q := 1835567435520, lo := 1831737, hi := 3663470, k := 3657169512815, N0 := 44876167009990741300167832803188528785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (985905472945699, 1), (1887527170381809241, 1)], hprime := hprime_7731, heq := rfl },
  { C := 3380195, D := 1824768, P := 1981808206033, Q := 1835548915200, lo := 1831907, hi := 3663812, k := 3656791630765, N0 := 44875261442951331055570050810759601235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1321, 1), (10369, 1), (7991551675446312119715433, 1)], hprime := hprime_7732, heq := rfl },
  { C := 3380195, D := 1824768, P := 1805923865017, Q := 1672644180480, lo := 18334699, hi := 36669396, k := 332941118965, N0 := 37263393962153775486475709534104564235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (579229528301, 1), (2667745821351039984589, 1)], hprime := hprime_7733, heq := rfl },
  { C := 3380195, D := 1824768, P := 1981568254681, Q := 1835326671360, lo := 1833960, hi := 3667917, k := 3652257046165, N0 := 44864395351158203944755564669971997035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (67, 1), (83, 1), (109, 1), (438467208761482570863492163, 1)], hprime := hprime_7734, heq := rfl },
  { C := 3380195, D := 1824768, P := 1981528262789, Q := 1835289630720, lo := 1834302, hi := 3668602, k := 3651501282065, N0 := 44862584463776235856299619143392439535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (64150349208571336850435941492121, 1)], hprime := hprime_7735, heq := rfl },
  { C := 3380195, D := 1824768, P := 1981388291167, Q := 1835159988480, lo := 1835502, hi := 3671002, k := 3648856107715, N0 := 44856246645752342014233364668355335485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (706987, 1), (3711141869, 1), (708951751702653313, 1)], hprime := hprime_7736, heq := rfl },
  { C := 3380195, D := 1824768, P := 1981328303329, Q := 1835104427520, lo := 1836017, hi := 3672032, k := 3647722461565, N0 := 44853530575081622971219043640001980035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (6761, 1), (244323817, 1), (4960286591346250091, 1)], hprime := hprime_7737, heq := rfl },
  { C := 3380195, D := 1824768, P := 1980988372247, Q := 1834789582080, lo := 1838941, hi := 3677879, k := 3641298466715, N0 := 44838141061224026472868822179603728485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (1090690583, 1), (11441224325626190133517, 1)], hprime := hprime_7738, heq := rfl },
  { C := 3380195, D := 1824768, P := 1790047083893, Q := 1657939046400, lo := 183896615, hi := 367793227, k := 32902771265, N0 := 36611069953786548036864332291240332735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (164201, 1), (407493451451, 1), (22689698416844839, 1)], hprime := hprime_7739, heq := rfl },
  { C := 3380195, D := 1824768, P := 1805863877179, Q := 1672588619520, lo := 18396730, hi := 36793457, k := 331807472815, N0 := 37260918420914147164589385327091368785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1545134498068179438714052885220459, 1)], hprime := hprime_7740, heq := rfl },
  { C := 3380195, D := 1824768, P := 1980868396571, Q := 1834678460160, lo := 1839975, hi := 3679947, k := 3639031174415, N0 := 44832710098545327634818357201337772785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3088626725886349, 1), (85989269799116113, 1)], hprime := hprime_7741, heq := rfl },
  { C := 3380195, D := 1824768, P := 188955097843, Q := 175010035200, lo := 1841339, hi := 3682674, k := 346870247815, N0 := 407944396873861701952831983398424185, pe := [(5, 1), (7, 1), (13, 1), (37, 1), (129643, 1), (28804056257, 1), (6489109893327161, 1)], hprime := hprime_7742, heq := rfl },
  { C := 3380195, D := 1824768, P := 1980688433057, Q := 1834511777280, lo := 1841529, hi := 3683055, k := 3635630235965, N0 := 44824564271269410379591705879634583235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (25439, 1), (40163, 1), (165391, 1), (2256413, 1), (54774971071, 1)], hprime := hprime_7743, heq := rfl },
  { C := 3380195, D := 1824768, P := 1980568457381, Q := 1834400655360, lo := 1842567, hi := 3685130, k := 3633362943665, N0 := 44819134130913552877339969095629619535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (10636026601, 1), (34404324407, 1), (5079064720187, 1)], hprime := hprime_7744, heq := rfl },
  { C := 3380195, D := 1824768, P := 1980508469543, Q := 1834345094400, lo := 1843086, hi := 3686169, k := 3632229297515, N0 := 44816419184084050326583909932766286485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (140102444579, 1), (13264905922124417001341, 1)], hprime := hprime_7745, heq := rfl },
  { C := 3380195, D := 1824768, P := 1980428485759, Q := 1834271013120, lo := 1843779, hi := 3687554, k := 3630717769315, N0 := 44812799382894933355588966545833552285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61, 1), (113, 1), (941, 1), (58738813429, 1), (4877437770285467, 1)], hprime := hprime_7746, heq := rfl },
  { C := 3380195, D := 1824768, P := 1980328506029, Q := 1834178411520, lo := 1844646, hi := 3689288, k := 3628828359065, N0 := 44808274836989247475794969360732882535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (227, 1), (79907, 1), (84051287, 1), (1218753585179654963, 1)], hprime := hprime_7747, heq := rfl },
  { C := 3380195, D := 1824768, P := 1805803889341, Q := 1672533058560, lo := 18459186, hi := 36918370, k := 330673826665, N0 := 37258442961906802976282933939504272535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (107, 1), (14439549960918109671640730045287, 1)], hprime := hprime_7748, heq := rfl },
  { C := 3380195, D := 1824768, P := 1980068558731, Q := 1833937647360, lo := 1846904, hi := 3693804, k := 3623915892415, N0 := 44796512086654157924868923332010430785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (29095255457417, 1), (63846156727495957027, 1)], hprime := hprime_7749, heq := rfl },
  { C := 3380195, D := 1824768, P := 1980028566839, Q := 1833900606720, lo := 1847252, hi := 3694500, k := 3623160128315, N0 := 44794702569810258729410858129199193285, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (191, 1), (28499, 1), (145460291, 1), (10811158052930633, 1)], hprime := hprime_7750, heq := rfl },
  { C := 3380195, D := 1824768, P := 1979908591163, Q := 1833789484800, lo := 1848296, hi := 3696589, k := 3620892836015, N0 := 44789274238564652165916323372568411985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (41, 1), (53, 1), (83, 1), (15413, 1), (1834331761, 1), (839328383038267, 1)], hprime := hprime_7751, heq := rfl },
  { C := 3380195, D := 1824768, P := 1979768619541, Q := 1833659842560, lo := 1849517, hi := 3699030, k := 3618247661665, N0 := 44782941601174658739382056521375557535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (63739079, 1), (20855039857, 1), (82178767116659, 1)], hprime := hprime_7752, heq := rfl },
  { C := 3380195, D := 1824768, P := 1979728627649, Q := 1833622801920, lo := 1849866, hi := 3699728, k := 3617491897565, N0 := 44781132358438373322523567383317984035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2953, 1), (279143, 1), (157091712103, 1), (14340501634457, 1)], hprime := hprime_7753, heq := rfl },
  { C := 3380195, D := 1824768, P := 1979308712783, Q := 1833233875200, lo := 1853539, hi := 3707076, k := 3609556374515, N0 := 44762137516273667363236018754980457485, pe := [(5, 1), (7, 1), (13, 1), (31, 3), (53, 1), (229926493, 1), (270987622157048837653, 1)], hprime := hprime_7754, heq := rfl },
  { C := 3380195, D := 1824768, P := 1979288716837, Q := 1833215354880, lo := 1853715, hi := 3707426, k := 3609178492465, N0 := 44761233100486234988756456234516918735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (467, 1), (3974640882573840727381551570967, 1)], hprime := hprime_7755, heq := rfl },
  { C := 3380195, D := 1824768, P := 1979228728999, Q := 1833159793920, lo := 1854241, hi := 3708479, k := 3608044846315, N0 := 44758519907945460621037683886077035285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (241, 1), (30127202797, 1), (1338379357734202237, 1)], hprime := hprime_7756, heq := rfl },
  { C := 3380195, D := 1824768, P := 1979188737107, Q := 1833122753280, lo := 1854592, hi := 3709181, k := 3607289082215, N0 := 44756711158602880005658431664576056985, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (15253168584162259, 1), (17382522065956903, 1)], hprime := hprime_7757, heq := rfl },
  { C := 3380195, D := 1824768, P := 1979168741161, Q := 1833104232960, lo := 1854768, hi := 3709532, k := 3606911200165, N0 := 44755806797636970386898784357063251035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (11113366912694280620653476631327, 1)], hprime := hprime_7758, heq := rfl },
  { C := 3380195, D := 1824768, P := 1979068761431, Q := 1833011631360, lo := 1855646, hi := 3711289, k := 3605021789915, N0 := 44751285129861229182400335851876053285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (193, 1), (599, 1), (861881, 1), (1114591, 1), (12848567, 1), (14612569, 1)], hprime := hprime_7759, heq := rfl },
  { C := 3380195, D := 1824768, P := 1978928789809, Q := 1832881989120, lo := 1856877, hi := 3713751, k := 3602376615565, N0 := 44744955178725850786141914435269106035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (140909, 1), (13167947255717761807505355301, 1)], hprime := hprime_7760, heq := rfl },
  { C := 3380195, D := 1824768, P := 1978868801971, Q := 1832826428160, lo := 1857405, hi := 3714808, k := 3601242969415, N0 := 44742242479578781219902379003385817785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (601, 1), (883, 1), (3496192246105387421251020473, 1)], hprime := hprime_7761, heq := rfl },
  { C := 3380195, D := 1824768, P := 1978808814133, Q := 1832770867200, lo := 1857934, hi := 3715865, k := 3600109323265, N0 := 44739529862663995787242716390928628735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (157, 1), (4523, 1), (17436833, 1), (163940719, 1), (913952165237, 1)], hprime := hprime_7762, heq := rfl },
  { C := 3380195, D := 1824768, P := 1978688838457, Q := 1832659745280, lo := 1858992, hi := 3717981, k := 3597842030965, N0 := 44734104875531277322663009624292548235, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (36303859351159, 1), (1648302796670614241, 1)], hprime := hprime_7763, heq := rfl },
  { C := 3380195, D := 1824768, P := 1978528870889, Q := 1832511582720, lo := 1860405, hi := 3720807, k := 3594818974565, N0 := 44726872071021865089942609256317947035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (80640539572198189995298991708783, 1)], hprime := hprime_7764, heq := rfl },
  { C := 3380195, D := 1824768, P := 1978508874943, Q := 1832493062400, lo := 1860582, hi := 3721160, k := 3594441092515, N0 := 44725968011574330627642495620034171485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (419609, 1), (1021081, 1), (5826109988173545737, 1)], hprime := hprime_7765, heq := rfl },
  { C := 3380195, D := 1824768, P := 1978468883051, Q := 1832456021760, lo := 1860935, hi := 3721868, k := 3593685328415, N0 := 44724159920090023080902225953941986785, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (1289, 1), (1297, 1), (6827, 1), (3778884982830268718443, 1)], hprime := hprime_7766, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977968984401, Q := 1831993013760, lo := 1865369, hi := 3730735, k := 3584238277165, N0 := 44701561860246833755894085856268398035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (131303, 1), (14117597063287061206133888503, 1)], hprime := hprime_7767, heq := rfl },
  { C := 3380195, D := 1824768, P := 132760199371, Q := 122962371840, lo := 1865443, hi := 3730882, k := 240562608895, N0 := 201381482978802386921806655920923905, pe := [(5, 1), (7, 1), (23, 1), (31, 1), (826151258711, 1), (9767926692529170181, 1)], hprime := hprime_7768, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977908996563, Q := 1831937452800, lo := 1865902, hi := 3731802, k := 3583104631015, N0 := 44698850476816310326932515535202696985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (743, 1), (274103, 1), (38349317, 1), (237327930426556423, 1)], hprime := hprime_7769, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977669045211, Q := 1831715208960, lo := 1868040, hi := 3736077, k := 3578570046415, N0 := 44688005765417057946884962445200884785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (691663117, 1), (2679224405602269047179127, 1)], hprime := hprime_7770, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977629053319, Q := 1831678168320, lo := 1868397, hi := 3736791, k := 3577814282315, N0 := 44686198441434068980223505760418959285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (358730557, 1), (5165564296971408670773187, 1)], hprime := hprime_7771, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977389101967, Q := 1831455924480, lo := 1870541, hi := 3741079, k := 3573279697715, N0 := 44675355265037453760333578633037665485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (61, 1), (1786495769529180782150363109947, 1)], hprime := hprime_7772, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977329114129, Q := 1831400363520, lo := 1871078, hi := 3742153, k := 3572146051565, N0 := 44672644676519010289310778899757590035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (26359519547, 1), (5405969054196036321119, 1)], hprime := hprime_7773, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977269126291, Q := 1831344802560, lo := 1871615, hi := 3743227, k := 3571012405415, N0 := 44669934170232850951867851985903613785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (587, 1), (13109, 1), (240724548868625266273455973, 1)], hprime := hprime_7774, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977189142507, Q := 1831270721280, lo := 1872332, hi := 3744661, k := 3569500877215, N0 := 44666320289768191598623751597650021985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11287, 1), (164102192872731247143378115997, 1)], hprime := hprime_7775, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977129154669, Q := 1831215160320, lo := 1872870, hi := 3745737, k := 3568367231065, N0 := 44663609975357361906200527929123610535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (71414625127, 1), (15336836498455808737, 1)], hprime := hprime_7776, heq := rfl },
  { C := 3380195, D := 1824768, P := 1977009178993, Q := 1831104038400, lo := 1873947, hi := 3747891, k := 3566099938765, N0 := 44658189593232554922093699050349085235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (491, 1), (4801, 1), (23537, 1), (143477, 1), (232630821396468871, 1)], hprime := hprime_7777, heq := rfl },
  { C := 3380195, D := 1824768, P := 188918067791, Q := 174975736320, lo := 1874486, hi := 3748970, k := 340669548275, N0 := 407784516646275008185511246574074125, pe := [(5, 3), (7, 1), (19, 1), (1517711071879, 1), (16161437070071557499, 1)], hprime := hprime_7778, heq := rfl },
  { C := 3380195, D := 1824768, P := 1976729235749, Q := 1830844753920, lo := 1876465, hi := 3752928, k := 3560809590065, N0 := 44645543314110202925975786635392291535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (1249, 1), (246752894293, 1), (39782237437459687, 1)], hprime := hprime_7779, heq := rfl },
  { C := 3380195, D := 1824768, P := 1976709239803, Q := 1830826233600, lo := 1876645, hi := 3753288, k := 3560431708015, N0 := 44644640076985509799474401193369507985, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (349499, 1), (7621111, 1), (40885462403225360903, 1)], hprime := hprime_7780, heq := rfl },
  { C := 3380195, D := 1824768, P := 1976589264127, Q := 1830715111680, lo := 1877727, hi := 3755452, k := 3558164415715, N0 := 44639220846112680685485791786560371485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (1109962067, 1), (20092922538667511150999, 1)], hprime := hprime_7781, heq := rfl },
  { C := 3380195, D := 1824768, P := 1976489284397, Q := 1830622510080, lo := 1878630, hi := 3757257, k := 3556275005465, N0 := 44634705071650635720878228673576949735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1850910432164654187056944999940989, 1)], hprime := hprime_7782, heq := rfl },
  { C := 3380195, D := 1824768, P := 1976429296559, Q := 1830566949120, lo := 1879172, hi := 3758341, k := 3555141359315, N0 := 44631995716616454253553521231688362285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5164189, 1), (2627639821, 1), (136392684512919511, 1)], hprime := hprime_7783, heq := rfl },
  { C := 3380195, D := 1824768, P := 1976369308721, Q := 1830511388160, lo := 1879714, hi := 3759426, k := 3554007713165, N0 := 44629286443814556919808686609225874035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (53, 2), (503, 1), (152777, 1), (1406786921520991547281, 1)], hprime := hprime_7784, heq := rfl },
  { C := 3380195, D := 1824768, P := 1976109361423, Q := 1830270624000, lo := 1882068, hi := 3764134, k := 3549095246515, N0 := 44617547211912729572726266936367793485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (27127, 1), (1229348921963, 1), (7925806284350077, 1)], hprime := hprime_7785, heq := rfl },
  { C := 3380195, D := 1824768, P := 1976069369531, Q := 1830233583360, lo := 1882431, hi := 3764859, k := 3548339482415, N0 := 44615741313289332254782605788304920785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (859, 1), (2153811459461893148047764231601, 1)], hprime := hprime_7786, heq := rfl },
  { C := 3380195, D := 1824768, P := 1976009381693, Q := 1830178022400, lo := 1882976, hi := 3765948, k := 3547205836265, N0 := 44613032533881139722517008082399027735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1289, 1), (35059, 1), (40937567840707574948967239, 1)], hprime := hprime_7787, heq := rfl },
  { C := 3380195, D := 1824768, P := 1975809422233, Q := 1829992819200, lo := 1884793, hi := 3769583, k := 3543427015765, N0 := 44604003863086994468597430536345656235, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (87293, 1), (516800949170034527192752853, 1)], hprime := hprime_7788, heq := rfl },
  { C := 3380195, D := 1824768, P := 1975689446557, Q := 1829881697280, lo := 1885885, hi := 3771768, k := 3541159723465, N0 := 44598587099182689362005005712319495735, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (31, 1), (53, 1), (1033, 1), (485316276959154947679212797, 1)], hprime := hprime_7789, heq := rfl },
  { C := 3380195, D := 1824768, P := 1975589466827, Q := 1829789095680, lo := 1886797, hi := 3773590, k := 3539270313215, N0 := 44594073380527747736894263084988553985, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (197, 1), (277, 1), (3821, 1), (4307876147, 1), (66411294011723, 1)], hprime := hprime_7790, heq := rfl },
  { C := 3380195, D := 1824768, P := 1975569470881, Q := 1829770575360, lo := 1886979, hi := 3773955, k := 3538892431165, N0 := 44593170664207520789732072165997732035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1373, 1), (359177398874477, 1), (3749743389354329, 1)], hprime := hprime_7791, heq := rfl },
  { C := 3380195, D := 1824768, P := 1975329519529, Q := 1829548331520, lo := 1889170, hi := 3778338, k := 3534357846565, N0 := 44582338781044593248144678906467395035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (263, 1), (310017649, 1), (22674275257178418604207, 1)], hprime := hprime_7792, heq := rfl },
  { C := 3380195, D := 1824768, P := 1975289527637, Q := 1829511290880, lo := 1889536, hi := 3779069, k := 3533602082465, N0 := 44580533595100991754559915526764048735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (631, 1), (719, 1), (33816961806581, 1), (120493927228921, 1)], hprime := hprime_7793, heq := rfl },
  { C := 3380195, D := 1824768, P := 1975269531691, Q := 1829492770560, lo := 1889719, hi := 3779435, k := 3533224200415, N0 := 44579631015834571696697512640150058785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (149, 1), (13612071922061, 1), (130208896914614333, 1)], hprime := hprime_7794, heq := rfl },
  { C := 3380195, D := 1824768, P := 1975109564123, Q := 1829344608000, lo := 1891184, hi := 3782365, k := 3530201144015, N0 := 44572410710632347768117780824942535985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (449, 1), (152817331, 1), (26937662418732952057481, 1)], hprime := hprime_7795, heq := rfl },
  { C := 3380195, D := 1824768, P := 1974989588447, Q := 1829233486080, lo := 1892285, hi := 3784566, k := 3527933851715, N0 := 44566995865481339111722388454192023485, pe := [(5, 1), (7, 2), (13, 2), (41, 1), (53, 1), (41684893, 1), (11882892114710264199833, 1)], hprime := hprime_7796, heq := rfl },
  { C := 3380195, D := 1824768, P := 1974809624933, Q := 1829066803200, lo := 1893938, hi := 3787873, k := 3524532913265, N0 := 44558874214496957128978346043761998735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (863, 1), (81058793, 1), (26414112013228962593971, 1)], hprime := hprime_7797, heq := rfl },
  { C := 3380195, D := 1824768, P := 1974669653311, Q := 1828937160960, lo := 1895226, hi := 3790449, k := 3521887738915, N0 := 44552557886509983529118855045412152285, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (7552001, 1), (37070270129, 1), (388193863620463, 1)], hprime := hprime_7798, heq := rfl },
  { C := 3380195, D := 1824768, P := 1805323986637, Q := 1672088570880, lo := 18974687, hi := 37949370, k := 321604657465, N0 := 37238642250210278278706744338147073735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (307, 1), (2437, 1), (1004141, 1), (926875991, 1), (2217667000841, 1)], hprime := hprime_7799, heq := rfl },
  { C := 3380195, D := 1824768, P := 1974389710067, Q := 1828677876480, lo := 1897808, hi := 3795613, k := 3516597390215, N0 := 44539926573663343844537795766005412985, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (601, 1), (53479, 1), (33636418069, 1), (74279146168943, 1)], hprime := hprime_7800, heq := rfl },
  { C := 3380195, D := 1824768, P := 1974129762769, Q := 1828437112320, lo := 1900213, hi := 3800423, k := 3511684923565, N0 := 44528199100978147599377189271079518035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3764197, 1), (350184607, 1), (864060689, 1), (1621191139, 1)], hprime := hprime_7801, heq := rfl },
  { C := 3380195, D := 1824768, P := 1974009787093, Q := 1828325990400, lo := 1901325, hi := 3802647, k := 3509417631265, N0 := 44522786942081753973257642334914912735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (16963870837, 1), (15547912154126122876871, 1)], hprime := hprime_7802, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973829823579, Q := 1828159307520, lo := 1902996, hi := 3805989, k := 3506016692815, N0 := 44514669320479294535927368076363748785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (396671829331, 1), (150114565111870166519, 1)], hprime := hprime_7803, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973789831687, Q := 1828122266880, lo := 1903368, hi := 3806732, k := 3505260928715, N0 := 44512865505073761935340485020428722485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (619, 1), (7868073849475681553114937439, 1)], hprime := hprime_7804, heq := rfl },
  { C := 3380195, D := 1824768, P := 1805263998799, Q := 1672033009920, lo := 19041176, hi := 38082348, k := 320471011315, N0 := 37236167531293491292619148325394870285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (144274889228579, 1), (41644134116304053, 1)], hprime := hprime_7805, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973489892497, Q := 1827844462080, lo := 1906161, hi := 3812318, k := 3499592697965, N0 := 44499338054489625989987060376119097235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1789, 1), (32749, 1), (31496181225695927949233449, 1)], hprime := hprime_7806, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973429904659, Q := 1827788901120, lo := 1906720, hi := 3813438, k := 3498459051815, N0 := 44496632811069651201655993905535469785, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (157, 1), (311, 1), (2906942811209204999424850109, 1)], hprime := hprime_7807, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973409908713, Q := 1827770380800, lo := 1906907, hi := 3813811, k := 3498081169765, N0 := 44495731081536833857452276819657838235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (90007, 1), (706898070176246591715792763, 1)], hprime := hprime_7808, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973309928983, Q := 1827677779200, lo := 1907841, hi := 3815679, k := 3496191759515, N0 := 44491222570926554025733479422646512485, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (43, 1), (53, 1), (4507, 1), (79998915317387140703975081, 1)], hprime := hprime_7809, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973289933037, Q := 1827659258880, lo := 1908028, hi := 3816053, k := 3495813877465, N0 := 44490320896215259437249677549719613735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (626251, 1), (2945980308354478997649810839, 1)], hprime := hprime_7810, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973189953307, Q := 1827566657280, lo := 1908963, hi := 3817923, k := 3493924467215, N0 := 44485812659712593384130456217461951985, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (31963, 1), (1088957318390724851802649901, 1)], hprime := hprime_7811, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973069977631, Q := 1827455535360, lo := 1910086, hi := 3820170, k := 3491657174915, N0 := 44480403077427769276846924289981788285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (167, 1), (3499, 1), (53633, 1), (58855756197432322718731, 1)], hprime := hprime_7812, heq := rfl },
  { C := 3380195, D := 1824768, P := 1973009989793, Q := 1827399974400, lo := 1910649, hi := 3821294, k := 3490523528765, N0 := 44477698409633783423574967555380855235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (71881, 1), (1115611784236961591584826303, 1)], hprime := hprime_7813, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972989993847, Q := 1827381454080, lo := 1910836, hi := 3821669, k := 3490145646715, N0 := 44476796871976295724390953714830788485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (21059459, 1), (87578807238591778491417421, 1)], hprime := hprime_7814, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972710050603, Q := 1827122169600, lo := 1913465, hi := 3826928, k := 3484855298015, N0 := 44464176304148116160913276173767677985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1061, 1), (4817, 1), (5615179, 1), (64249144575978718093, 1)], hprime := hprime_7815, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972590074927, Q := 1827011047680, lo := 1914595, hi := 3829186, k := 3482588005715, N0 := 44458768037579838190907709357105101485, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1249, 1), (47615245259906560889393150881, 1)], hprime := hprime_7816, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972570078981, Q := 1826992527360, lo := 1914783, hi := 3829563, k := 3482210123665, N0 := 44457866691797680136743398761882599535, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (124560197, 1), (778983871017749848717963, 1)], hprime := hprime_7817, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972530087089, Q := 1826955486720, lo := 1915160, hi := 3830317, k := 3481454359565, N0 := 44456064027644125406274735177912962035, pe := [(5, 1), (7, 1), (13, 1), (41, 1), (53, 1), (157, 1), (115839490457, 1), (2472313813300355701, 1)], hprime := hprime_7818, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972390115467, Q := 1826825844480, lo := 1916480, hi := 3832957, k := 3478809185215, N0 := 44449754990919678317163967502010577985, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (191, 1), (4413781, 1), (91478890387, 1), (1838542682839, 1)], hprime := hprime_7819, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972330127629, Q := 1826770283520, lo := 1917046, hi := 3834090, k := 3477675539065, N0 := 44447051255091579311130569387572102535, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (9841124387, 1), (26755491077179047213001, 1)], hprime := hprime_7820, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972290135737, Q := 1826733242880, lo := 1917424, hi := 3834846, k := 3476919774965, N0 := 44445248810224115603541566655405396235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (149, 1), (1153, 1), (119747, 1), (5269979629667838840263, 1)], hprime := hprime_7821, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972210151953, Q := 1826659161600, lo := 1918180, hi := 3836358, k := 3475408246765, N0 := 44441644030132233699803391616973449235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (194528767, 1), (1382373857, 1), (6853201544973631, 1)], hprime := hprime_7822, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972170160061, Q := 1826622120960, lo := 1918559, hi := 3837115, k := 3474652482665, N0 := 44439841694907815503654219310708208535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (61184521, 1), (20117993981, 1), (1497128227059209, 1)], hprime := hprime_7823, heq := rfl },
  { C := 3380195, D := 1824768, P := 1972030188439, Q := 1826492478720, lo := 1919884, hi := 3839765, k := 3472007308315, N0 := 44433533809435346284661671106771213285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (5132502142350095472733272741601, 1)], hprime := hprime_7824, heq := rfl },
  { C := 3380195, D := 1824768, P := 1971930208709, Q := 1826399877120, lo := 1920832, hi := 3841661, k := 3470117898065, N0 := 44429028451062624906837998454427023535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (479, 1), (15199957, 1), (8725768355650369428907, 1)], hprime := hprime_7825, heq := rfl },
  { C := 3380195, D := 1824768, P := 132727160063, Q := 122931768960, lo := 1920943, hi := 3841883, k := 233554050275, N0 := 201281258907108495906859927787799325, pe := [(5, 2), (7, 1), (13, 1), (23, 1), (36037062068383, 1), (106744307788994567, 1)], hprime := hprime_7826, heq := rfl },
  { C := 3380195, D := 1824768, P := 1971810233033, Q := 1826288755200, lo := 1921971, hi := 3843939, k := 3467850605765, N0 := 44423622322533734409909124942843026235, pe := [(5, 1), (7, 1), (13, 1), (19, 2), (53, 1), (132895486403, 1), (38398058774657793083, 1)], hprime := hprime_7827, heq := rfl },
  { C := 3380195, D := 1824768, P := 1805104031231, Q := 1671884847360, lo := 19220801, hi := 38441600, k := 317447954915, N0 := 37229568682873226204998270519694368285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (75193, 1), (91801, 1), (191507, 1), (1167861283527527909, 1)], hprime := hprime_7828, heq := rfl },
  { C := 3380195, D := 1824768, P := 1971670261411, Q := 1826159112960, lo := 1923302, hi := 3846600, k := 3465205431415, N0 := 44417315588313243061034796210871419785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (942983, 1), (469405073, 1), (143487940294236169, 1)], hprime := hprime_7829, heq := rfl },
  { C := 3380195, D := 1824768, P := 1971630269519, Q := 1826122072320, lo := 1923682, hi := 3847361, k := 3464449667315, N0 := 44415513746482529666364860821162774285, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (1187, 1), (9637642858429603669994703637, 1)], hprime := hprime_7830, heq := rfl },
  { C := 3380195, D := 1824768, P := 1789967100109, Q := 1657864965120, lo := 192742858, hi := 385485712, k := 31391243065, N0 := 36607798269266929887330991141460878535, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (193, 1), (341980386084297208706395087531, 1)], hprime := hprime_7831, heq := rfl },
  { C := 3380195, D := 1824768, P := 1971210354653, Q := 1825733145600, lo := 1927688, hi := 3855373, k := 3456514144265, N0 := 44396596613826329940057126550488991735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (5419, 1), (1211411, 1), (4449176609, 1), (9004799835067, 1)], hprime := hprime_7832, heq := rfl },
  { C := 3380195, D := 1824768, P := 1971190358707, Q := 1825714625280, lo := 1927879, hi := 3855755, k := 3456136262215, N0 := 44395695898491683576671840904199916985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (599, 1), (11389347209, 1), (269853432407334939629, 1)], hprime := hprime_7833, heq := rfl },
  { C := 3380195, D := 1824768, P := 1805044043393, Q := 1671829286400, lo := 19289046, hi := 38578089, k := 316314308765, N0 := 37227094265474814375370208178171195235, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (1777, 1), (3373, 1), (91583, 1), (165426208754644371019, 1)], hprime := hprime_7834, heq := rfl },
  { C := 3380195, D := 1824768, P := 1971070383031, Q := 1825603503360, lo := 1929027, hi := 3858052, k := 3453868969915, N0 := 44390291798359135041379830271793033285, pe := [(5, 1), (7, 2), (13, 1), (53, 2), (307, 1), (34180225001177, 1), (472839262460711, 1)], hprime := hprime_7835, heq := rfl },
  { C := 3380195, D := 1824768, P := 1970970403301, Q := 1825510901760, lo := 1929985, hi := 3859967, k := 3451979559665, N0 := 44385788632847323892352766137478155535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1019, 1), (53744030212217, 1), (33608742230774983, 1)], hprime := hprime_7836, heq := rfl },
  { C := 3380195, D := 1824768, P := 1805024047447, Q := 1671810766080, lo := 19311903, hi := 38623804, k := 315936426715, N0 := 37226269477949184684067492468647048485, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (109, 1), (1013, 1), (26459, 1), (27809890575623338125527, 1)], hprime := hprime_7837, heq := rfl },
  { C := 3380195, D := 1824768, P := 1970830431679, Q := 1825381259520, lo := 1931328, hi := 3862653, k := 3449334385315, N0 := 44379484584881447573754282840092456285, pe := [(5, 1), (7, 1), (13, 3), (53, 1), (347, 1), (136417, 1), (1430054599, 1), (160863567126211, 1)], hprime := hprime_7838, heq := rfl },
  { C := 3380195, D := 1824768, P := 1970770443841, Q := 1825325698560, lo := 1931904, hi := 3863805, k := 3448200739165, N0 := 44376782987092736040797578030732560035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1153, 1), (163661, 1), (336276132322358232872537, 1)], hprime := hprime_7839, heq := rfl },
  { C := 3380195, D := 1824768, P := 1970610476273, Q := 1825177536000, lo := 1933442, hi := 3866882, k := 3445177682765, N0 := 44369579128347338828192410100744877235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (75955069, 1), (24223744679410726686948181, 1)], hprime := hprime_7840, heq := rfl },
  { C := 3380195, D := 1824768, P := 1970490500597, Q := 1825066414080, lo := 1934598, hi := 3869193, k := 3442910390465, N0 := 44364176618038950208777940643909244735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1839692167449261878862862975073989, 1)], hprime := hprime_7841, heq := rfl },
  { C := 3380195, D := 1824768, P := 1970430512759, Q := 1825010853120, lo := 1935176, hi := 3870349, k := 3441776744315, N0 := 44361475486233182099440515144630577285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (751, 1), (124136923, 1), (130677511554097149133, 1)], hprime := hprime_7842, heq := rfl },
  { C := 3380195, D := 1824768, P := 1970370524921, Q := 1824955292160, lo := 1935755, hi := 3871507, k := 3440643098165, N0 := 44358774436659698123682962464778009035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (113, 1), (16222113917, 1), (143353513663170705547, 1)], hprime := hprime_7843, heq := rfl },
  { C := 3380195, D := 1824768, P := 1970230553299, Q := 1824825649920, lo := 1937107, hi := 3874210, k := 3437997923815, N0 := 44352472307447118255281511620667957785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1637, 1), (289439, 1), (554532237400877291350559, 1)], hprime := hprime_7844, heq := rfl },
  { C := 3380195, D := 1824768, P := 1970190561407, Q := 1824788609280, lo := 1937493, hi := 3874983, k := 3437242159715, N0 := 44350671781332950997889541341776899485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (67, 1), (8802869, 1), (2567444003, 1), (41880794942039, 1)], hprime := hprime_7845, heq := rfl },
  { C := 3380195, D := 1824768, P := 1804964059609, Q := 1671755205120, lo := 19380804, hi := 38761605, k := 314802780565, N0 := 37223795170193818365879260553025341035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3967, 1), (255137, 1), (373806172321, 1), (4079916456151, 1)], hprime := hprime_7846, heq := rfl },
  { C := 3380195, D := 1824768, P := 1969930614109, Q := 1824547845120, lo := 1940010, hi := 3880017, k := 3432329693065, N0 := 44338969252440608605290356739434428535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (63401616181716357118248560045521, 1)], hprime := hprime_7847, heq := rfl },
  { C := 3380195, D := 1824768, P := 1969830634379, Q := 1824455243520, lo := 1940980, hi := 3881957, k := 3430440282815, N0 := 44334468690951128352959265220279358785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4943, 1), (82307, 1), (4518838903952319682229959, 1)], hprime := hprime_7848, heq := rfl },
  { C := 3380195, D := 1824768, P := 1969690662757, Q := 1824325601280, lo := 1942340, hi := 3884677, k := 3427795108465, N0 := 44328168288616515289735143584117390735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (103903, 1), (17691490864259837880513459563, 1)], hprime := hprime_7849, heq := rfl },
  { C := 3380195, D := 1824768, P := 1969630674919, Q := 1824270040320, lo := 1942923, hi := 3885844, k := 3426661462315, N0 := 44325468253241202294796022343853379285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (492421, 1), (95014859, 1), (39286014440526475681, 1)], hprime := hprime_7850, heq := rfl },
  { C := 3380195, D := 1824768, P := 1969530695189, Q := 1824177438720, lo := 1943897, hi := 3887790, k := 3424772052065, N0 := 44320968377020756488963870986582469535, pe := [(5, 1), (7, 3), (13, 2), (19, 1), (53, 1), (90164831948249, 1), (1684192634370347, 1)], hprime := hprime_7851, heq := rfl },
  { C := 3380195, D := 1824768, P := 1969510699243, Q := 1824158918400, lo := 1944091, hi := 3888180, k := 3424394170015, N0 := 44320068429187428705657398321603653985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (83, 1), (337, 1), (1301, 1), (1861, 1), (459167, 1), (882136967396821, 1)], hprime := hprime_7852, heq := rfl },
  { C := 3380195, D := 1824768, P := 188844007687, Q := 174907138560, lo := 1944539, hi := 3889074, k := 328268149195, N0 := 407464850199124309252443031563505205, pe := [(5, 1), (7, 1), (109, 1), (106805989567267184600902498443907, 1)], hprime := hprime_7853, heq := rfl },
  { C := 3380195, D := 1824768, P := 1969210760053, Q := 1823881113600, lo := 1947018, hi := 3894033, k := 3418725939265, N0 := 44306570308117967070458612605936076735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (6538446088783943348332923219469, 1)], hprime := hprime_7854, heq := rfl },
  { C := 3380195, D := 1824768, P := 132710640409, Q := 122916467520, lo := 1949961, hi := 3899920, k := 230049770965, N0 := 201231156226048740644651018473902635, pe := [(5, 1), (7, 2), (23, 1), (31, 1), (1487, 1), (774691230557779449813973033, 1)], hprime := hprime_7855, heq := rfl },
  { C := 3380195, D := 1824768, P := 1968870828971, Q := 1823566268160, lo := 1950347, hi := 3900691, k := 3412301944415, N0 := 44291274922814942143202811781946042785, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (31, 1), (53, 1), (860907540402827, 1), (2992160419967209, 1)], hprime := hprime_7856, heq := rfl },
  { C := 3380195, D := 1824768, P := 1968790845187, Q := 1823492186880, lo := 1951132, hi := 3902261, k := 3410790416215, N0 := 44287676392376654391534971019897634985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1131697051215491, 1), (1622801664739066129, 1)], hprime := hprime_7857, heq := rfl },
  { C := 3380195, D := 1824768, P := 1968670869511, Q := 1823381064960, lo := 1952311, hi := 3904619, k := 3408523123915, N0 := 44282278870826836542632785941578687285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (619, 1), (45952568863687, 1), (64556838345585203, 1)], hprime := hprime_7858, heq := rfl },
  { C := 3380195, D := 1824768, P := 1968610881673, Q := 1823325504000, lo := 1952901, hi := 3905799, k := 3407389477765, N0 := 44279580233400353818551502631558362235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4291765969, 1), (427838829216379707275081, 1)], hprime := hprime_7859, heq := rfl },
  { C := 3380195, D := 1824768, P := 1968390926267, Q := 1823121780480, lo := 1955068, hi := 3910132, k := 3403232775215, N0 := 44269685933046125861992375727684907985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (89, 1), (1993637, 1), (208301129, 1), (2614194268096373, 1)], hprime := hprime_7860, heq := rfl },
  { C := 3380195, D := 1824768, P := 1968330938429, Q := 1823066219520, lo := 1955660, hi := 3911316, k := 3402099129065, N0 := 44266987679370302427950498908319712535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1611593, 1), (1139035686954049209636607013, 1)], hprime := hprime_7861, heq := rfl },
  { C := 3380195, D := 1824768, P := 1968310942483, Q := 1823047699200, lo := 1955857, hi := 3911711, k := 3401721247015, N0 := 44266088279752202201843178372848224985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (281, 1), (362157421, 1), (18037658936121801613639, 1)], hprime := hprime_7862, heq := rfl },
  { C := 3380195, D := 1824768, P := 1968130978969, Q := 1822881016320, lo := 1957635, hi := 3915267, k := 3398320308565, N0 := 44257994094350720834776657650735333035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (19469, 1), (13466749294978540787749973323, 1)], hprime := hprime_7863, heq := rfl },
  { C := 3380195, D := 1824768, P := 131636862899, Q := 121921873920, lo := 195877431, hi := 391754858, k := 2271615815, N0 := 197987859302846699329242209382425785, pe := [(5, 1), (7, 1), (23, 1), (33940493, 1), (7246437207258129649019609, 1)], hprime := hprime_7864, heq := rfl },
  { C := 3380195, D := 1824768, P := 1967971011401, Q := 1822732853760, lo := 1959219, hi := 3918435, k := 3395297252165, N0 := 44250799884193328628876567200076623035, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (455658977, 1), (309778003275561280654109, 1)], hprime := hprime_7865, heq := rfl },
  { C := 3380195, D := 1824768, P := 1967911023563, Q := 1822677292800, lo := 1959814, hi := 3919624, k := 3394163606015, N0 := 44248102206143494129893800116694121985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1543, 1), (2137, 1), (556463821755971407063371829, 1)], hprime := hprime_7866, heq := rfl },
  { C := 3380195, D := 1824768, P := 1967771051941, Q := 1822547650560, lo := 1961203, hi := 3922402, k := 3391518431665, N0 := 44241807943819429707300182331014227535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (991, 1), (1459, 1), (1831, 1), (162011, 1), (304151, 1), (73631083381, 1)], hprime := hprime_7867, heq := rfl },
  { C := 3380195, D := 1824768, P := 1967591088427, Q := 1822380967680, lo := 1962992, hi := 3925980, k := 3388117493215, N0 := 44233715978689619946890227733406013985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1483, 1), (28031, 1), (69593, 1), (290138791, 1), (2185320103361, 1)], hprime := hprime_7868, heq := rfl },
  { C := 3380195, D := 1824768, P := 1804744104203, Q := 1671551481600, lo := 19637742, hi := 39275481, k := 310646078015, N0 := 37214723411967017230927988761946817985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (677, 1), (36073, 1), (63191199439539679693610759, 1)], hprime := hprime_7869, heq := rfl },
  { C := 3380195, D := 1824768, P := 1967311145183, Q := 1822121683200, lo := 1965782, hi := 3931561, k := 3382827144515, N0 := 44221129948420776486959134351304567485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (39855043, 1), (46010747322933664502211973, 1)], hprime := hprime_7870, heq := rfl },
  { C := 3380195, D := 1824768, P := 1967291149237, Q := 1822103162880, lo := 1965982, hi := 3931960, k := 3382449262465, N0 := 44220231014785619684471093125914308735, pe := [(5, 1), (7, 2), (13, 1), (29, 1), (43, 2), (53, 1), (197, 1), (6967, 1), (844523, 1), (4214802929931031, 1)], hprime := hprime_7871, heq := rfl },
  { C := 3380195, D := 1824768, P := 1967111185723, Q := 1821936480000, lo := 1967780, hi := 3935557, k := 3379048324015, N0 := 44212141023230629129978086194532475985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (839, 1), (11587, 1), (59362880821, 1), (3176920476840163, 1)], hprime := hprime_7872, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966991210047, Q := 1821825358080, lo := 1968981, hi := 3937960, k := 3376781031715, N0 := 44206748106688722761548779004075083485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (733, 1), (2593885409, 1), (3153212941, 1), (305768851207, 1)], hprime := hprime_7873, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966871234371, Q := 1821714236160, lo := 1970184, hi := 3940365, k := 3374513739415, N0 := 44201355519075952927438963091322087785, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (113, 1), (47713, 1), (2556121617396788581016167, 1)], hprime := hprime_7874, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966771254641, Q := 1821621634560, lo := 1971188, hi := 3942372, k := 3372624329165, N0 := 44196861947330624029397061223385450035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2999, 1), (216641, 1), (87056367161, 1), (32403096254591, 1)], hprime := hprime_7875, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966691270857, Q := 1821547553280, lo := 1971991, hi := 3943980, k := 3371112800965, N0 := 44193267254398929178123285367888338235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3083, 1), (594422609072135486297625335083, 1)], hprime := hprime_7876, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966591291127, Q := 1821454951680, lo := 1972997, hi := 3945991, k := 3369223390715, N0 := 44188774093815020947980747597082196485, pe := [(5, 1), (7, 3), (13, 1), (53, 1), (37396297582430294420849710441111, 1)], hprime := hprime_7877, heq := rfl },
  { C := 3380195, D := 1824768, P := 1804664120419, Q := 1671477400320, lo := 19732887, hi := 39465771, k := 309134549815, N0 := 37211424864901248778636193266308291785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (89, 1), (17609, 1), (87587, 1), (37549943, 1), (10323272758531, 1)], hprime := hprime_7878, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966471315451, Q := 1821343829760, lo := 1974205, hi := 3948407, k := 3366956098415, N0 := 44183382602632706228269235943343856785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1384849, 1), (90813561563, 1), (14568625023036257, 1)], hprime := hprime_7879, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966411327613, Q := 1821288268800, lo := 1974810, hi := 3949616, k := 3365822452265, N0 := 44180686980389975068783289345613835735, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (61, 1), (947, 1), (45569, 1), (53536815385001663905111, 1)], hprime := hprime_7880, heq := rfl },
  { C := 3380195, D := 1824768, P := 1789927108217, Q := 1657827924480, lo := 197493328, hi := 394986654, k := 30635478965, N0 := 36606162481828643568284235779521884235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1352388893831, 1), (1122445701805667633519, 1)], hprime := hprime_7881, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966231364099, Q := 1821121585920, lo := 1976626, hi := 3953249, k := 3362421513815, N0 := 44172600607055486391804686468980367785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5650790511553069, 1), (324157814060719711, 1)], hprime := hprime_7882, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966211368153, Q := 1821103065600, lo := 1976828, hi := 3953654, k := 3362043631765, N0 := 44171702166814034390795882160146704235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (379, 1), (67160773, 1), (71961792538129801091567, 1)], hprime := hprime_7883, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966171376261, Q := 1821066024960, lo := 1977233, hi := 3954462, k := 3361287867665, N0 := 44169905313741891766638231148954743535, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (67, 1), (229729854710726307376126706033, 1)], hprime := hprime_7884, heq := rfl },
  { C := 3380195, D := 1824768, P := 1966031404639, Q := 1820936382720, lo := 1978649, hi := 3957295, k := 3358642693315, N0 := 44163616615802387049616007477774228285, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (261625050299472095314807070156537, 1)], hprime := hprime_7885, heq := rfl },
  { C := 3380195, D := 1824768, P := 1804604132581, Q := 1671421839360, lo := 19804859, hi := 39609714, k := 308000903665, N0 := 37208951050539587261927198267243179535, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (6121, 1), (8131601503657802750492902259, 1)], hprime := hprime_7886, heq := rfl },
  { C := 3380195, D := 1824768, P := 1965731465449, Q := 1820658577920, lo := 1981691, hi := 3963380, k := 3352974462565, N0 := 44150142342095324152580339395675419035, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (4639, 1), (20771452574538475585648729949, 1)], hprime := hprime_7887, heq := rfl },
  { C := 3380195, D := 1824768, P := 1965571497881, Q := 1820510415360, lo := 1983318, hi := 3966634, k := 3349951406165, N0 := 44142956903381572861866683017133957035, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (42570200833584783052010167383163, 1)], hprime := hprime_7888, heq := rfl },
  { C := 3380195, D := 1824768, P := 1965431526259, Q := 1820380773120, lo := 1984744, hi := 3969486, k := 3347306231815, N0 := 44136670124195364595041491799229089785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (571, 1), (1873, 1), (1711348320542379768686279273, 1)], hprime := hprime_7889, heq := rfl },
  { C := 3380195, D := 1824768, P := 1965391534367, Q := 1820343732480, lo := 1985152, hi := 3970301, k := 3346550467715, N0 := 44134873983803017795242738556396655485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (49625578183, 1), (55794011220692612053, 1)], hprime := hprime_7890, heq := rfl },
  { C := 3380195, D := 1824768, P := 1965211570853, Q := 1820177049600, lo := 1986990, hi := 3973976, k := 3343149529265, N0 := 44126791804315019930837649470494246735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (754639, 1), (2424799542649833301214729851, 1)], hprime := hprime_7891, heq := rfl },
  { C := 3380195, D := 1824768, P := 1804544144743, Q := 1671366278400, lo := 19877362, hi := 39754721, k := 306867257515, N0 := 37206477318410209878798076087604166485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1621, 1), (951805636200337343023809700859, 1)], hprime := hprime_7892, heq := rfl },
  { C := 3380195, D := 1824768, P := 1965091595177, Q := 1820065927680, lo := 1988217, hi := 3976430, k := 3340882236965, N0 := 44121404095817775355800287510356470235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1829624884752966011022197284277689, 1)], hprime := hprime_7893, heq := rfl },
  { C := 3380195, D := 1824768, P := 1965031607339, Q := 1820010366720, lo := 1988831, hi := 3977659, k := 3339748590815, N0 := 44118710364917579268651415759426730785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (4113887777, 1), (444716356007587219996667, 1)], hprime := hprime_7894, heq := rfl },
  { C := 3380195, D := 1824768, P := 1965011611393, Q := 1819991846400, lo := 1989036, hi := 3978068, k := 3339370708765, N0 := 44117812472891354824841763580100395235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3187, 1), (5943097, 1), (9644681503, 1), (10014838068317, 1)], hprime := hprime_7895, heq := rfl },
  { C := 3380195, D := 1824768, P := 1964831647879, Q := 1819825163520, lo := 1990881, hi := 3981759, k := 3335969770315, N0 := 44109731855816755498454258063293871285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (89, 1), (439, 1), (825247, 1), (8120591, 1), (104266844449331, 1)], hprime := hprime_7896, heq := rfl },
  { C := 3380195, D := 1824768, P := 1964791655987, Q := 1819788122880, lo := 1991292, hi := 3982580, k := 3335214006215, N0 := 44107936263639636255854656949968764985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3037, 1), (602260915754415375833715462847, 1)], hprime := hprime_7897, heq := rfl },
  { C := 3380195, D := 1824768, P := 1964611692473, Q := 1819621440000, lo := 1993142, hi := 3986280, k := 3331813067765, N0 := 44099856551120162398845752446849332235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (113, 1), (1972435997599, 1), (8204810351701728647, 1)], hprime := hprime_7898, heq := rfl },
  { C := 3380195, D := 1824768, P := 1964591696527, Q := 1819602919680, lo := 1993348, hi := 3986692, k := 3331435185715, N0 := 44098958850969267600055803512850561485, pe := [(5, 1), (7, 1), (13, 2), (19, 2), (53, 1), (3001, 1), (13665571, 1), (9501599866737219113, 1)], hprime := hprime_7899, heq := rfl },
  { C := 3380195, D := 1824768, P := 1964371741121, Q := 1819399196160, lo := 1995614, hi := 3991226, k := 3327278483165, N0 := 44089084752346175126285432581322144035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (883, 1), (2070537562080253669658360436523, 1)], hprime := hprime_7900, heq := rfl },
  { C := 3380195, D := 1824768, P := 1964191777607, Q := 1819232513280, lo := 1997473, hi := 3994943, k := 3323877544715, N0 := 44081006766704668074453857286150794485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (45728582993, 1), (39973897506572222415623, 1)], hprime := hprime_7901, heq := rfl },
  { C := 3380195, D := 1824768, P := 1964131789769, Q := 1819176952320, lo := 1998094, hi := 3996184, k := 3322743898565, N0 := 44078314269288733991003077826612543035, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (29, 1), (53, 1), (107, 1), (109, 1), (8389, 1), (37893988715208475645559, 1)], hprime := hprime_7902, heq := rfl },
  { C := 3380195, D := 1824768, P := 1963991818147, Q := 1819047310080, lo := 1999543, hi := 3999083, k := 3320098724215, N0 := 44072032095110437204650764496569230985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1117, 1), (4027, 1), (38134277, 1), (10654313945488705273, 1)], hprime := hprime_7903, heq := rfl },
  { C := 3380195, D := 1824768, P := 1963891838417, Q := 1818954708480, lo := 2000580, hi := 4001156, k := 3318209313965, N0 := 44067545101947838992998688182720529235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (347, 1), (353, 1), (1283, 1), (11627885720794644601027313, 1)], hprime := hprime_7904, heq := rfl },
  { C := 3380195, D := 1824768, P := 188788462609, Q := 174855690240, lo := 2000652, hi := 4001302, k := 318967099885, N0 := 407225182620781137579018471613943315, pe := [(5, 1), (7, 1), (37, 1), (281, 1), (102090256566461, 1), (10961607394785577, 1)], hprime := hprime_7905, heq := rfl },
  { C := 3380195, D := 1824768, P := 1963471923551, Q := 1818565781760, lo := 2004947, hi := 4009891, k := 3310273790915, N0 := 44048702225044211889316109853814324285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2351, 1), (442237, 1), (2067187, 1), (849881511957955511, 1)], hprime := hprime_7906, heq := rfl },
  { C := 3380195, D := 1824768, P := 1963391939767, Q := 1818491700480, lo := 2005781, hi := 4011559, k := 3308762262715, N0 := 44045113562480020167233007422897820485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1200685897, 1), (1521181581356309407487087, 1)], hprime := hprime_7907, heq := rfl },
  { C := 3380195, D := 1824768, P := 1804364181229, Q := 1671199595520, lo := 20098122, hi := 40196242, k := 303466319065, N0 := 37199056615415782530889946465243722535, pe := [(5, 1), (7, 2), (13, 1), (17, 1), (53, 1), (151, 1), (85846135835121905310279968461, 1)], hprime := hprime_7908, heq := rfl },
  { C := 3380195, D := 1824768, P := 1962972024901, Q := 1818102773760, lo := 2010173, hi := 4020343, k := 3300826739665, N0 := 44026275482459634189043010227180735535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (62954486022377879255354029509721, 1)], hprime := hprime_7909, heq := rfl },
  { C := 3380195, D := 1824768, P := 132677601101, Q := 122885864640, lo := 2010734, hi := 4021465, k := 223041212345, N0 := 201130969573503610610762109351440455, pe := [(5, 1), (7, 1), (23, 1), (139, 1), (151, 1), (165293, 1), (4259063, 1), (16909189569402181, 1)], hprime := hprime_7910, heq := rfl },
  { C := 3380195, D := 1824768, P := 1962912037063, Q := 1818047212800, lo := 2010802, hi := 4021602, k := 3299693093515, N0 := 44023584657100144155049644762639834485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (372689, 1), (5524430537833, 1), (886674143844847, 1)], hprime := hprime_7911, heq := rfl },
  { C := 3380195, D := 1824768, P := 1962672085711, Q := 1817824968960, lo := 2013323, hi := 4026644, k := 3295158508915, N0 := 44012822177985025354874911098737222285, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (631, 1), (1447, 1), (912859, 1), (1441559541524495747, 1)], hprime := hprime_7912, heq := rfl },
  { C := 3380195, D := 1824768, P := 1962632093819, Q := 1817787928320, lo := 2013744, hi := 4027485, k := 3294402744815, N0 := 44011028559382725318192257651638496785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (447404481848809, 1), (4079189882541217651, 1)], hprime := hprime_7913, heq := rfl },
  { C := 3380195, D := 1824768, P := 1962512118143, Q := 1817676806400, lo := 2015008, hi := 4030013, k := 3292135452515, N0 := 44005647922861916231023958162145251485, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (55603, 1), (5122669, 1), (492814278298794290029, 1)], hprime := hprime_7914, heq := rfl },
  { C := 3380195, D := 1824768, P := 1962392142467, Q := 1817565684480, lo := 2016273, hi := 4032543, k := 3289868160215, N0 := 44000267615270243678175149950356402985, pe := [(5, 1), (7, 2), (13, 1), (29, 2), (53, 1), (76777, 1), (4036852464375164254830661, 1)], hprime := hprime_7915, heq := rfl },
  { C := 3380195, D := 1824768, P := 1962372146521, Q := 1817547164160, lo := 2016484, hi := 4032966, k := 3289490278165, N0 := 43999370929317519860203632455946189035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (419, 1), (601, 1), (5779, 1), (2337738167, 1), (536317717382927, 1)], hprime := hprime_7916, heq := rfl },
  { C := 3380195, D := 1824768, P := 1962312158683, Q := 1817491603200, lo := 2017118, hi := 4034233, k := 3288356632015, N0 := 43996680926280871162008995185666279985, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (131, 1), (821, 1), (29491741, 1), (198383609, 1), (152601357499, 1)], hprime := hprime_7917, heq := rfl },
  { C := 3380195, D := 1824768, P := 1962072207331, Q := 1817269359360, lo := 2019656, hi := 4039309, k := 3283822047415, N0 := 43985921736457117705029174298807635785, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (4793, 1), (110289757, 1), (118983249111074983571, 1)], hprime := hprime_7918, heq := rfl },
  { C := 3380195, D := 1824768, P := 24136477619, Q := 22355172000, lo := 20220401, hi := 40440799, k := 4034836295, N0 := 6656275882705179887093869260523705, pe := [(5, 1), (7, 1), (19, 1), (23, 1), (226706982233, 1), (1919627383830657503, 1)], hprime := hprime_7919, heq := rfl },
  { C := 3380195, D := 1824768, P := 1804264201499, Q := 1671106993920, lo := 20222919, hi := 40445834, k := 301576908815, N0 := 37194934322433316745973824306144972785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (6344079589, 1), (12796002204459351629749, 1)], hprime := hprime_7920, heq := rfl },
  { C := 3380195, D := 1824768, P := 1961612300573, Q := 1816843392000, lo := 2024541, hi := 4049079, k := 3275130760265, N0 := 43965303633572075108695496467773559735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (857, 1), (941, 1), (329053, 1), (6870470996247820745149, 1)], hprime := hprime_7921, heq := rfl },
  { C := 3380195, D := 1824768, P := 1961532316789, Q := 1816769310720, lo := 2025393, hi := 4050784, k := 3273619232065, N0 := 43961718369942294241247137239802489535, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (61, 1), (22073, 1), (196901911, 1), (129738954675205691, 1)], hprime := hprime_7922, heq := rfl },
  { C := 3380195, D := 1824768, P := 1961472328951, Q := 1816713749760, lo := 2026033, hi := 4052063, k := 3272485585915, N0 := 43959029518157623413170719441487969285, pe := [(5, 1), (7, 1), (13, 2), (53, 1), (67, 1), (2092872033625598704503164940929, 1)], hprime := hprime_7923, heq := rfl },
  { C := 3380195, D := 1824768, P := 1961412341113, Q := 1816658188800, lo := 2026673, hi := 4053343, k := 3271351939765, N0 := 43956340748605236718674174462599548235, pe := [(5, 1), (7, 2), (13, 1), (17, 2), (53, 1), (109, 1), (619, 1), (849989573711, 1), (15711137766703, 1)], hprime := hprime_7924, heq := rfl },
  { C := 3380195, D := 1824768, P := 1961372349221, Q := 1816621148160, lo := 2027100, hi := 4054197, k := 3270596175665, N0 := 43954548281254914552109740487466211535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (353, 1), (2243, 1), (93251, 1), (163486588298428718171, 1)], hprime := hprime_7925, heq := rfl },
  { C := 3380195, D := 1824768, P := 1961312361383, Q := 1816565587200, lo := 2027741, hi := 4055479, k := 3269462529515, N0 := 43951859648756334746912983540954622485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (51241, 1), (96323167, 1), (369267970081005599137, 1)], hprime := hprime_7926, heq := rfl },
  { C := 3380195, D := 1824768, P := 1961292365437, Q := 1816547066880, lo := 2027955, hi := 4055906, k := 3269084647465, N0 := 43950963456197315730420702963101003735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (714169, 1), (9633519167, 1), (264908060429100043, 1)], hprime := hprime_7927, heq := rfl },
  { C := 3380195, D := 1824768, P := 1961192385707, Q := 1816454465280, lo := 2029024, hi := 4058045, k := 3267195237215, N0 := 43946482630456027537259088106209741985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (367, 1), (2212658567960861, 1), (2244173277254297, 1)], hprime := hprime_7928, heq := rfl },
  { C := 3380195, D := 1824768, P := 1960992426247, Q := 1816269262080, lo := 2031166, hi := 4062330, k := 3263416416715, N0 := 43937521664242485597434798554311378485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (311, 1), (9871, 1), (5774911, 1), (1457111533, 1), (10076057059, 1)], hprime := hprime_7929, heq := rfl },
  { C := 3380195, D := 1824768, P := 1960772470841, Q := 1816065538560, lo := 2033529, hi := 4067054, k := 3259259714165, N0 := 43927665656721902511236447896524785035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (8609, 1), (36407473, 1), (178931047, 1), (32480440599071, 1)], hprime := hprime_7930, heq := rfl },
  { C := 3380195, D := 1824768, P := 1960712483003, Q := 1816009977600, lo := 2034174, hi := 4068345, k := 3258126068015, N0 := 43924977846546164041838419144274187985, pe := [(5, 1), (7, 3), (13, 1), (31, 1), (53, 1), (47881, 1), (2077971253, 1), (12052128784503817, 1)], hprime := hprime_7931, heq := rfl },
  { C := 3380195, D := 1824768, P := 1960472531651, Q := 1815787733760, lo := 2036760, hi := 4073517, k := 3253591483415, N0 := 43914227428166051500045032329532791785, pe := [(5, 1), (7, 1), (13, 1), (53, 2), (23227, 1), (1479275249562004721149341989, 1)], hprime := hprime_7932, heq := rfl },
  { C := 3380195, D := 1824768, P := 1960412543813, Q := 1815732172800, lo := 2037407, hi := 4074812, k := 3252457837265, N0 := 43911540029151733698546367674412690735, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (43, 1), (53, 1), (1472799825292219, 1), (1513302054966943, 1)], hprime := hprime_7933, heq := rfl },
  { C := 3380195, D := 1824768, P := 1960332560029, Q := 1815658091520, lo := 2038271, hi := 4076540, k := 3250946309065, N0 := 43907956958382863059894616964470932535, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (290952913, 1), (34005847087, 1), (6345731003791, 1)], hprime := hprime_7934, heq := rfl },
  { C := 3380195, D := 1824768, P := 188751432557, Q := 174821391360, lo := 2039916, hi := 4079829, k := 312766400345, N0 := 407065443405228476714057622746790055, pe := [(5, 1), (7, 1), (7109, 1), (1636016491792008024894229137097, 1)], hprime := hprime_7935, heq := rfl },
  { C := 3380195, D := 1824768, P := 1960112604623, Q := 1815454368000, lo := 2040652, hi := 4081301, k := 3246789606515, N0 := 43898104267564406694751136690203673485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (11414621, 1), (11893991913101, 1), (13408165576759, 1)], hprime := hprime_7936, heq := rfl },
  { C := 3380195, D := 1824768, P := 1960032620839, Q := 1815380286720, lo := 2041519, hi := 4083035, k := 3245278078315, N0 := 43894521745010763613298538109769243285, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (839, 1), (4454479632049, 1), (25633653883469851, 1)], hprime := hprime_7937, heq := rfl },
  { C := 3380195, D := 1824768, P := 1959992628947, Q := 1815343246080, lo := 2041953, hi := 4083903, k := 3244522314215, N0 := 43892730538555464828292154032502760985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (21929424788628516884852528438033, 1)], hprime := hprime_7938, heq := rfl },
  { C := 3380195, D := 1824768, P := 132661081447, Q := 122870563200, lo := 2042575, hi := 4085147, k := 219536933035, N0 := 201080885602018235839082109542874965, pe := [(5, 1), (7, 1), (23, 1), (53, 1), (137, 1), (293, 1), (761, 1), (1949493353, 1), (79141528959457, 1)], hprime := hprime_7939, heq := rfl },
  { C := 3380195, D := 1824768, P := 1959932641109, Q := 1815287685120, lo := 2042604, hi := 4085205, k := 3243388668065, N0 := 43890043797399420095432471932791453535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (527123, 1), (3452763100386944346951729383, 1)], hprime := hprime_7940, heq := rfl },
  { C := 3380195, D := 1824768, P := 1959632701919, Q := 1815009880320, lo := 2045867, hi := 4091731, k := 3237720437315, N0 := 43876611325103458434832153725626404285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1819473826460852516476556239918159, 1)], hprime := hprime_7941, heq := rfl },
  { C := 3380195, D := 1824768, P := 1959572714081, Q := 1814954319360, lo := 2046521, hi := 4093039, k := 3236586791165, N0 := 43873925077341118503451708542471692035, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (1487, 1), (3829729, 1), (5391209, 1), (1911579431401177, 1)], hprime := hprime_7942, heq := rfl },
  { C := 3380195, D := 1824768, P := 1959512726243, Q := 1814898758400, lo := 2047175, hi := 4094348, k := 3235453145015, N0 := 43871238911811062705651136178743078985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (50024661267803, 1), (36367083700375529513, 1)], hprime := hprime_7943, heq := rfl },
  { C := 3380195, D := 1824768, P := 1959372754621, Q := 1814769116160, lo := 2048704, hi := 4097405, k := 3232807970665, N0 := 43864971512033148585815972738922256535, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (53, 1), (2741, 1), (28837, 1), (78832849, 1), (17171780518196069, 1)], hprime := hprime_7944, heq := rfl },
  { C := 3380195, D := 1824768, P := 1959332762729, Q := 1814732075520, lo := 2049141, hi := 4098280, k := 3232052206565, N0 := 43863180908614600113728656004113835035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (89, 1), (20437268476478391282282068834081, 1)], hprime := hprime_7945, heq := rfl },
  { C := 3380195, D := 1824768, P := 1959312766783, Q := 1814713555200, lo := 2049360, hi := 4098717, k := 3231674324515, N0 := 43862285620610706566614976439947307485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (3068720119, 1), (11105361271, 1), (7624580963273, 1)], hprime := hprime_7946, heq := rfl },
  { C := 3380195, D := 1824768, P := 1959272774891, Q := 1814676514560, lo := 2049798, hi := 4099592, k := 3230918560415, N0 := 43860495072013680850247574918089618785, pe := [(5, 1), (7, 1), (13, 1), (19, 1), (53, 1), (2003, 1), (16619, 1), (40853, 1), (263628523, 1), (267011812367, 1)], hprime := hprime_7947, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958912847863, Q := 1814343148800, lo := 2053745, hi := 4107486, k := 3224116683515, N0 := 43844381779286132074538417609892404485, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (3271, 1), (84528286133, 1), (226749364740733537, 1)], hprime := hprime_7948, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958892851917, Q := 1814324628480, lo := 2053964, hi := 4107926, k := 3223738801465, N0 := 43843486683157568172444441291053441735, pe := [(5, 1), (7, 2), (13, 1), (19, 1), (53, 1), (859, 1), (1373, 1), (11590508135090532977691319, 1)], hprime := hprime_7949, heq := rfl },
  { C := 3380195, D := 1824768, P := 59302814141, Q := 54926208000, lo := 2053968, hi := 4107932, k := 97594150505, N0 := 40182256995402849176727222408409495, pe := [(5, 1), (23, 1), (349410930394807384145454107899213, 1)], hprime := hprime_7950, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958792872187, Q := 1814232026880, lo := 2055064, hi := 4110125, k := 3221849391215, N0 := 43839011339568555551274347729235459985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (67, 1), (307, 1), (88381284045856920581011479331, 1)], hprime := hprime_7951, heq := rfl },
  { C := 3380195, D := 1824768, P := 76016818217, Q := 70406702080, lo := 2055134, hi := 4110266, k := 125029222565, N0 := 66024192252815492526667727333324635, pe := [(5, 1), (13, 2), (23, 1), (191, 1), (3701, 1), (4805804496193367584725331, 1)], hprime := hprime_7952, heq := rfl },
  { C := 3380195, D := 1824768, P := 1804004254201, Q := 1670866229760, lo := 20554828, hi := 41109653, k := 296664442165, N0 := 37184217429698599441730253345027513035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (17701169, 1), (41970703, 1), (2075502149597617687, 1)], hprime := hprime_7953, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958732884349, Q := 1814176465920, lo := 2055724, hi := 4111446, k := 3220715745065, N0 := 43836326243058193490012122018046136535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (224261, 1), (8105748596717407877075747369, 1)], hprime := hprime_7954, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958672896511, Q := 1814120904960, lo := 2056385, hi := 4112768, k := 3219582098915, N0 := 43833641228780115562329769126282912285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1817691943967659778657672366837359, 1)], hprime := hprime_7955, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958532924889, Q := 1813991262720, lo := 2057929, hi := 4115855, k := 3216936924565, N0 := 43827376515256816472770451121047997035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (371387, 1), (4086503, 1), (8173132621, 1), (146518054289, 1)], hprime := hprime_7956, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958472937051, Q := 1813935701760, lo := 2058591, hi := 4117180, k := 3215803278415, N0 := 43824691775086352323687674294038436785, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (61, 1), (395321, 1), (7249550813, 1), (1485055708500029, 1)], hprime := hprime_7957, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958432945159, Q := 1813898661120, lo := 2059033, hi := 4118064, k := 3215047514315, N0 := 43822901993990645187399085753491007285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2399, 1), (5227, 1), (512567333, 1), (282735404628817951, 1)], hprime := hprime_7958, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958292973537, Q := 1813769018880, lo := 2060582, hi := 4121160, k := 3212402339965, N0 := 43816638047968664677918580729566351235, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (20357, 1), (48271664983, 1), (80392936881305453, 1)], hprime := hprime_7959, heq := rfl },
  { C := 3380195, D := 1824768, P := 1958232985699, Q := 1813713457920, lo := 2061246, hi := 4122489, k := 3211268693815, N0 := 43813953636727337063155295180261187785, pe := [(5, 1), (7, 1), (13, 1), (31, 1), (53, 1), (313909, 1), (1452169, 1), (207613823, 1), (619278909583, 1)], hprime := hprime_7960, heq := rfl },
  { C := 3380195, D := 1824768, P := 1957773078941, Q := 1813287490560, lo := 2066354, hi := 4132706, k := 3202577406665, N0 := 43793375882483042676679214080966452535, pe := [(5, 1), (7, 3), (13, 1), (41, 1), (53, 1), (1094845573, 1), (825635494287236970737, 1)], hprime := hprime_7961, heq := rfl },
  { C := 3380195, D := 1824768, P := 1957693095157, Q := 1813213409280, lo := 2067246, hi := 4134488, k := 3201065878465, N0 := 43789797636008174541380002110689180735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (162749929, 1), (330290800747, 1), (33780679896503, 1)], hprime := hprime_7962, heq := rfl },
  { C := 3380195, D := 1824768, P := 1957513131643, Q := 1813046726400, lo := 2069254, hi := 4138505, k := 3197664940015, N0 := 43781747115949568105225948503834963985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (18947, 1), (637543, 1), (54793884251, 1), (2742987301709, 1)], hprime := hprime_7963, heq := rfl },
  { C := 3380195, D := 1824768, P := 1957473139751, Q := 1813009685760, lo := 2069701, hi := 4139399, k := 3196909175915, N0 := 43779958211998225060456003370499259285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (5779, 1), (6983, 1), (86341, 1), (45107327, 1), (11551255058641, 1)], hprime := hprime_7964, heq := rfl },
  { C := 3380195, D := 1824768, P := 1957413151913, Q := 1812954124800, lo := 2070372, hi := 4140740, k := 3195775529765, N0 := 43777274924598113937950979686684118235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (14675099, 1), (123703052904958613439313211, 1)], hprime := hprime_7965, heq := rfl },
  { C := 3380195, D := 1824768, P := 1957213192453, Q := 1812768921600, lo := 2072611, hi := 4145219, k := 3191996709265, N0 := 43768331227164240049899982214266586735, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (131, 1), (776154221, 1), (2550089146250892480677, 1)], hprime := hprime_7966, heq := rfl },
  { C := 3380195, D := 1824768, P := 1957113212723, Q := 1812676320000, lo := 2073732, hi := 4147462, k := 3190107299015, N0 := 43763859721081820329123953558999900985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (191, 1), (1457508112283207, 1), (6519045363375547, 1)], hprime := hprime_7967, heq := rfl },
  { C := 3380195, D := 1824768, P := 1957033228939, Q := 1812602238720, lo := 2074631, hi := 4149258, k := 3188595770815, N0 := 43760282680680452819662876273638750785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (359, 1), (431, 1), (11727923751782325111086653571, 1)], hprime := hprime_7968, heq := rfl },
  { C := 3380195, D := 1824768, P := 1956993237047, Q := 1812565198080, lo := 2075080, hi := 4150157, k := 3187840006715, N0 := 43758494215301291820652252843908908485, pe := [(5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (31, 1), (53, 1), (16453, 1), (201720187, 1), (54602990238731573, 1)], hprime := hprime_7969, heq := rfl },
  { C := 3380195, D := 1824768, P := 1956973241101, Q := 1812546677760, lo := 2075305, hi := 4150607, k := 3187462124665, N0 := 43757599996317092010076919932281670535, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (2081639275683967, 1), (20271799338253289, 1)], hprime := hprime_7970, heq := rfl },
  { C := 3380195, D := 1824768, P := 1956933249209, Q := 1812509637120, lo := 2075755, hi := 4151506, k := 3186706360565, N0 := 43755811585759453766786211715502561035, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (15957043, 1), (16244188555641698307061909, 1)], hprime := hprime_7971, heq := rfl },
  { C := 3380195, D := 1824768, P := 1956913253263, Q := 1812491116800, lo := 2075980, hi := 4151956, k := 3186328478515, N0 := 43754917394186015334070836410350689485, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (53, 1), (927149, 1), (242840218693, 1), (350381862181049, 1)], hprime := hprime_7972, heq := rfl },
  { C := 3380195, D := 1824768, P := 1789847124433, Q := 1657753843200, lo := 207733916, hi := 415467829, k := 29123950765, N0 := 36602891016595116441630555481545361235, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 2), (257, 1), (3842564194844333812049505121, 1)], hprime := hprime_7973, heq := rfl },
  { C := 3380195, D := 1824768, P := 1956693297857, Q := 1812287393280, lo := 2078458, hi := 4156913, k := 3182171775965, N0 := 43745081889914942887120775396138163235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (6101, 1), (14856133, 1), (20014058451794001288233, 1)], hprime := hprime_7974, heq := rfl },
  { C := 3380195, D := 1824768, P := 1803824290687, Q := 1670699546880, lo := 20791125, hi := 41582248, k := 293263503715, N0 := 37176798946975843700478689847171747485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (502973, 1), (3065067577351631058287958043, 1)], hprime := hprime_7975, heq := rfl },
  { C := 3380195, D := 1824768, P := 1956573322181, Q := 1812176271360, lo := 2079812, hi := 4159621, k := 3179904483665, N0 := 43739717535386392248767294153012559535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (3980549, 1), (455665065156531164390793041, 1)], hprime := hprime_7976, heq := rfl },
  { C := 3380195, D := 1824768, P := 1956513334343, Q := 1812120710400, lo := 2080490, hi := 4160977, k := 3178770837515, N0 := 43737035481470543129960362760588906485, pe := [(5, 1), (7, 2), (13, 1), (53, 1), (1381, 1), (1949, 1), (96262806464141620503752033, 1)], hprime := hprime_7977, heq := rfl },
  { C := 3380195, D := 1824768, P := 1956373362721, Q := 1811991068160, lo := 2082074, hi := 4164145, k := 3176125663165, N0 := 43730777675459111261110361587146324035, pe := [(5, 1), (7, 2), (13, 1), (31, 1), (53, 1), (167, 1), (1456537903, 1), (34355948156668945777, 1)], hprime := hprime_7978, heq := rfl },
  { C := 3380195, D := 1824768, P := 1956193399207, Q := 1811824385280, lo := 2084114, hi := 4168225, k := 3172724724715, N0 := 43722732582731257641227914062414654485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (2826367, 1), (641492342645032873679626217, 1)], hprime := hprime_7979, heq := rfl },
  { C := 3380195, D := 1824768, P := 1803764302849, Q := 1670643985920, lo := 20871114, hi := 41742225, k := 292129857565, N0 := 37174326283866160053887914320072024035, pe := [(5, 1), (7, 1), (13, 1), (23, 1), (29, 1), (53, 1), (691, 1), (6829, 1), (42899, 1), (51169, 1), (223121154250903, 1)], hprime := hprime_7980, heq := rfl },
  { C := 3380195, D := 1824768, P := 1955593520827, Q := 1811268775680, lo := 2090946, hi := 4181889, k := 3161388263215, N0 := 43695920952070214257644822242672203985, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (151, 1), (5717059, 1), (268635079, 1), (7813422093164249, 1)], hprime := hprime_7981, heq := rfl },
  { C := 3380195, D := 1824768, P := 1955533532989, Q := 1811213214720, lo := 2091632, hi := 4183261, k := 3160254617065, N0 := 43693240241281672653975813567541504535, pe := [(5, 1), (7, 2), (13, 1), (23, 1), (53, 1), (86122296431, 1), (130672893774214236899, 1)], hprime := hprime_7982, heq := rfl },
  { C := 3380195, D := 1824768, P := 1955413557313, Q := 1811102092800, lo := 2093005, hi := 4186007, k := 3157987324765, N0 := 43687879066401441847377414675558403235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (751, 1), (289559, 1), (318679, 1), (239837311005788011, 1)], hprime := hprime_7983, heq := rfl },
  { C := 3380195, D := 1824768, P := 1955013638393, Q := 1810731686400, lo := 2097597, hi := 4195191, k := 3150429683765, N0 := 43670010859066658573245744263479820235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (21818150907956932556223189717683, 1)], hprime := hprime_7984, heq := rfl },
  { C := 3380195, D := 1824768, P := 1954993642447, Q := 1810713166080, lo := 2097827, hi := 4195651, k := 3150051801715, N0 := 43669117544637584232049012365539673485, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (101323, 1), (17872245012761728057086934493, 1)], hprime := hprime_7985, heq := rfl },
  { C := 3380195, D := 1824768, P := 1954873666771, Q := 1810602044160, lo := 2099209, hi := 4198416, k := 3147784509415, N0 := 43663757849938467829888324223226357785, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (109, 1), (937, 1), (2591, 1), (353705719, 1), (19344533448053887, 1)], hprime := hprime_7986, heq := rfl },
  { C := 3380195, D := 1824768, P := 1954713699203, Q := 1810453881600, lo := 2101055, hi := 4202108, k := 3144761453015, N0 := 43656612102007191680393282021015442985, pe := [(5, 1), (7, 1), (13, 2), (19, 1), (53, 1), (5659, 1), (1295168032404611603460494143, 1)], hprime := hprime_7987, heq := rfl },
  { C := 3380195, D := 1824768, P := 1954573727581, Q := 1810324239360, lo := 2102674, hi := 4205344, k := 3142116278665, N0 := 43650360052255649162134378207399804535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (83, 1), (30241, 1), (372067, 1), (9428411, 1), (205573279927919, 1)], hprime := hprime_7988, heq := rfl },
  { C := 3380195, D := 1824768, P := 1954533735689, Q := 1810287198720, lo := 2103136, hi := 4206270, k := 3141360514565, N0 := 43648573834558921147640278508650007035, pe := [(5, 1), (7, 1), (13, 1), (29, 1), (53, 1), (1933, 1), (32288876956616968181438376737, 1)], hprime := hprime_7989, heq := rfl },
  { C := 3380195, D := 1824768, P := 1954393764067, Q := 1810157556480, lo := 2104758, hi := 4209513, k := 3138715340215, N0 := 43642322360433367564440484431017062985, pe := [(5, 1), (7, 1), (13, 1), (43, 1), (53, 1), (10867, 1), (163860833, 1), (23635636687953235843, 1)], hprime := hprime_7990, heq := rfl },
  { C := 3380195, D := 1824768, P := 1954293784337, Q := 1810064954880, lo := 2105918, hi := 4211833, k := 3136825929965, N0 := 43637857295879871640754493297461481235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (257, 1), (263, 1), (26772398433157326727797683479, 1)], hprime := hprime_7991, heq := rfl },
  { C := 3380195, D := 1824768, P := 1954173808661, Q := 1809953832960, lo := 2107312, hi := 4214621, k := 3134558637665, N0 := 43632499519934051688790837608423813535, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (149, 1), (397, 1), (22741, 1), (496453, 1), (2709307838745610061, 1)], hprime := hprime_7992, heq := rfl },
  { C := 3380195, D := 1824768, P := 1954033837039, Q := 1809824190720, lo := 2108941, hi := 4217879, k := 3131913463315, N0 := 43626249197060475975709263002756258285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (443057, 1), (24466847, 1), (166887189471436927121, 1)], hprime := hprime_7993, heq := rfl },
  { C := 3380195, D := 1824768, P := 132628042139, Q := 122839960320, lo := 2109408, hi := 4218812, k := 212528374415, N0 := 200980736368621866786251019431075185, pe := [(5, 1), (7, 1), (23, 1), (41, 1), (271, 1), (329111, 1), (68275204088377079243677, 1)], hprime := hprime_7994, heq := rfl },
  { C := 3380195, D := 1824768, P := 1953873869471, Q := 1809676028160, lo := 2110806, hi := 4221608, k := 3128890406915, N0 := 43619106519134474146529472725786380285, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1808795625923055117003088232460559, 1)], hprime := hprime_7995, heq := rfl },
  { C := 3380195, D := 1824768, P := 1953733897849, Q := 1809546385920, lo := 2112440, hi := 4224877, k := 3126245232565, N0 := 43612857155637546658546414346756649035, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (661, 1), (1709, 1), (3361951, 1), (476203267675487376391, 1)], hprime := hprime_7996, heq := rfl },
  { C := 3380195, D := 1824768, P := 1953673910011, Q := 1809490824960, lo := 2113142, hi := 4226280, k := 3125111586415, N0 := 43610178994049813195853463073835024785, pe := [(5, 1), (7, 1), (13, 2), (41, 1), (53, 1), (1777, 1), (33688220213, 1), (56677136308496723, 1)], hprime := hprime_7997, heq := rfl },
  { C := 3380195, D := 1824768, P := 1953613922173, Q := 1809435264000, lo := 2113844, hi := 4227684, k := 3123977940265, N0 := 43607500914694363866740384620339499735, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (1875505961033, 1), (964174149634147039333, 1)], hprime := hprime_7998, heq := rfl },
  { C := 3380195, D := 1824768, P := 1953493946497, Q := 1809324142080, lo := 2115249, hi := 4230495, k := 3121710647965, N0 := 43602145002680317609253846171626747235, pe := [(5, 1), (7, 1), (13, 1), (53, 1), (205951, 1), (8779235188639477426764355439, 1)], hprime := hprime_7999, heq := rfl }]
