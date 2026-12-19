import bandC_k2_dfs_core
theorem s1 : (bandC_rootRun 6 177905 101376).2 = 5 := by native_decide
theorem s2 : (bandC_rootRun 7 5437705 2985984).2 = 6124 := by native_decide
theorem s3 : ¬ BandCSol 7 5437705 2985984 :=
  bandC_elim 7 5437705 2985984 (by decide) (by decide) (by decide) (by decide) (by native_decide)
#print axioms s1
#print axioms s2
#print axioms s3
