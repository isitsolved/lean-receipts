import N18.Triple.Frames4

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows4_10_0 : Tested law f4_10 low4 f4_10.left := by
  refine tested [(0,0,139311919), (0,139311919,0), (80000000,0,59311919), (80000000,59311919,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_10_1 : Tested law f4_10 high4 f4_10.right := by
  refine tested [(0,0,139311919), (0,139311919,0), (80000000,0,59311919), (80000000,59311919,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_11_0 : Tested law f4_11 low4 f4_11.left := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_11_1 : Tested law f4_11 high4 f4_11.right := by
  refine tested [(0,0,160000000), (0,160000000,0), (80000000,0,80000000), (80000000,80000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_12_0 : Tested law f4_12 low4 f4_12.left := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_12_1 : Tested law f4_12 high4 f4_12.right := by
  refine tested [(0,0,240000000), (0,160000000,80000000), (80000000,0,160000000), (80000000,160000000,0)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_13_0 : Tested law f4_13 low4 f4_13.left := by
  refine tested [(0,0,324313291), (0,160000000,164313291), (80000000,0,244313291), (80000000,160000000,84313291)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_13_1 : Tested law f4_13 high4 f4_13.right := by
  refine tested [(0,0,324313291), (0,160000000,164313291), (80000000,0,244313291), (80000000,160000000,84313291)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_14_0 : Tested law f4_14 low4 f4_14.left := by
  refine tested [(0,0,404753029), (0,160000000,244753029), (80000000,0,324753029), (80000000,160000000,164753029)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_14_1 : Tested law f4_14 high4 f4_14.right := by
  refine tested [(0,0,404753029), (0,160000000,244753029), (80000000,0,324753029), (80000000,160000000,164753029)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_15_0 : Tested law f4_15 low4 f4_15.left := by
  refine tested [(0,0,482439318), (0,160000000,322439318), (80000000,0,402439318), (80000000,160000000,242439318)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_15_1 : Tested law f4_15 high4 f4_15.right := by
  refine tested [(0,0,482439318), (0,160000000,322439318), (80000000,0,402439318), (80000000,160000000,242439318)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_16_0 : Tested law f4_16 low4 f4_16.left := by
  refine tested [(0,0,551735660), (0,160000000,391735660), (80000000,0,471735660), (80000000,160000000,311735660)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_16_1 : Tested law f4_16 high4 f4_16.right := by
  refine tested [(0,0,551735660), (0,160000000,391735660), (80000000,0,471735660), (80000000,160000000,311735660)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_17_0 : Tested law f4_17 low4 f4_17.left := by
  refine tested [(0,0,611591645), (0,160000000,451591645), (80000000,0,531591645), (80000000,160000000,371591645)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_17_1 : Tested law f4_17 high4 f4_17.right := by
  refine tested [(0,0,611591645), (0,160000000,451591645), (80000000,0,531591645), (80000000,160000000,371591645)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_18_0 : Tested law f4_18 low4 f4_18.left := by
  refine tested [(0,0,676066052), (0,160000000,516066052), (80000000,0,596066052), (80000000,160000000,436066052)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_18_1 : Tested law f4_18 high4 f4_18.right := by
  refine tested [(0,0,676066052), (0,160000000,516066052), (80000000,0,596066052), (80000000,160000000,436066052)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_19_0 : Tested law f4_19 low4 f4_19.left := by
  refine tested [(0,0,737443375), (0,160000000,577443375), (80000000,0,657443375), (80000000,160000000,497443375)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_19_1 : Tested law f4_19 high4 f4_19.right := by
  refine tested [(0,0,737443375), (0,160000000,577443375), (80000000,0,657443375), (80000000,160000000,497443375)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_20_0 : Tested law f4_20 low4 f4_20.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_20_1 : Tested law f4_20 high4 f4_20.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_21_0 : Tested law f4_21 low4 f4_21.left := by
  refine tested [(0,44868529,760000000), (0,160000000,644868529), (44868529,0,760000000), (80000000,0,724868529), (80000000,160000000,564868529)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_21_1 : Tested law f4_21 high4 f4_21.right := by
  refine tested [(0,44868529,760000000), (0,160000000,644868529), (44868529,0,760000000), (80000000,0,724868529), (80000000,160000000,564868529)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_22_0 : Tested law f4_22 low4 f4_22.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_22_1 : Tested law f4_22 high4 f4_22.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_23_0 : Tested law f4_23 low4 f4_23.left := by
  refine tested [(0,108742814,760000000), (0,160000000,708742814), (80000000,28742814,760000000), (80000000,160000000,628742814)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_23_1 : Tested law f4_23 high4 f4_23.right := by
  refine tested [(0,108742814,760000000), (0,160000000,708742814), (80000000,28742814,760000000), (80000000,160000000,628742814)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_24_0 : Tested law f4_24 low4 f4_24.left := by
  refine tested [(0,133855733,760000000), (0,160000000,733855733), (80000000,53855733,760000000), (80000000,160000000,653855733)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_24_1 : Tested law f4_24 high4 f4_24.right := by
  refine tested [(0,133855733,760000000), (0,160000000,733855733), (80000000,53855733,760000000), (80000000,160000000,653855733)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_25_0 : Tested law f4_25 low4 f4_25.left := by
  refine tested [(0,156314124,760000000), (0,160000000,756314124), (80000000,76314124,760000000), (80000000,160000000,676314124)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_25_1 : Tested law f4_25 high4 f4_25.right := by
  refine tested [(0,156314124,760000000), (0,160000000,756314124), (80000000,76314124,760000000), (80000000,160000000,676314124)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows4_26_0 : Tested law f4_26 low4 f4_26.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_26_1 : Tested law f4_26 high4 f4_26.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_27_0 : Tested law f4_27 low4 f4_27.left := by
  refine tested [(23665936,160000000,760000000), (80000000,103665936,760000000), (80000000,160000000,703665936)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_27_1 : Tested law f4_27 high4 f4_27.right := by
  refine tested [(23665936,160000000,760000000), (80000000,103665936,760000000), (80000000,160000000,703665936)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_28_0 : Tested law f4_28 low4 f4_28.left := by
  refine tested [(39805168,160000000,760000000), (80000000,119805168,760000000), (80000000,160000000,719805168)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_28_1 : Tested law f4_28 high4 f4_28.right := by
  refine tested [(39805168,160000000,760000000), (80000000,119805168,760000000), (80000000,160000000,719805168)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_29_0 : Tested law f4_29 low4 f4_29.left := by
  refine tested [(53103398,160000000,760000000), (80000000,133103398,760000000), (80000000,160000000,733103398)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_29_1 : Tested law f4_29 high4 f4_29.right := by
  refine tested [(53103398,160000000,760000000), (80000000,133103398,760000000), (80000000,160000000,733103398)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_30_0 : Tested law f4_30 low4 f4_30.left := by
  refine tested [(66445950,160000000,760000000), (80000000,146445950,760000000), (80000000,160000000,746445950)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_30_1 : Tested law f4_30 high4 f4_30.right := by
  refine tested [(66445950,160000000,760000000), (80000000,146445950,760000000), (80000000,160000000,746445950)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_31_0 : Tested law f4_31 low4 f4_31.left := by
  refine tested [(73681303,160000000,760000000), (80000000,153681303,760000000), (80000000,160000000,753681303)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows4_31_1 : Tested law f4_31 high4 f4_31.right := by
  refine tested [(73681303,160000000,760000000), (80000000,153681303,760000000), (80000000,160000000,753681303)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

private theorem rows4_32_0_0 : testAt law f4_32 low4 f4_32.left (78000000,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_32_0_1 : testAt law f4_32 low4 f4_32.left (80000000,158000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_32_0_2 : testAt law f4_32 low4 f4_32.left (80000000,160000000,758000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows4_32_0 : Tested law f4_32 low4 f4_32.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows4_32_0_0,rows4_32_0_1,rows4_32_0_2⟩

private theorem rows4_32_1_0 : testAt law f4_32 high4 f4_32.right (78000000,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_32_1_1 : testAt law f4_32 high4 f4_32.right (80000000,158000000,760000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

private theorem rows4_32_1_2 : testAt law f4_32 high4 f4_32.right (80000000,160000000,758000000) = true := by
  unfold testAt
  refine splitRows 6 (by decide +kernel) ?_
  decide +kernel

theorem rows4_32_1 : Tested law f4_32 high4 f4_32.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows4_32_1_0,rows4_32_1_1,rows4_32_1_2⟩


end
end N18.Triple
