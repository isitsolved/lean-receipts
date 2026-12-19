import N18.Triple.Frames11

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows11_48_1 : Tested law f11_48 high11 f11_48.right := by
  refine tested [(77486521,160000000,760000000), (80000000,157486521,760000000), (80000000,160000000,757486521)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_49_0 : Tested law f11_49 low11 f11_49.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows11_49_1 : Tested law f11_49 high11 f11_49.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel


end
end N18.Triple
