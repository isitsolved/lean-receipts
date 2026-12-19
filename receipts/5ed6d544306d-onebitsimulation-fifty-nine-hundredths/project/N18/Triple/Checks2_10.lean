import N18.Triple.Frames2

namespace N18.Triple
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 1000000000

theorem rows2_19_1 : Tested law f2_19 high2 f2_19.right := by
  refine tested [(0,0,625000518), (0,160000000,465000518), (80000000,0,545000518), (80000000,160000000,385000518)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_20_0 : Tested law f2_20 low2 f2_20.left := by
  refine tested [(0,0,691045248), (0,160000000,531045248), (80000000,0,611045248), (80000000,160000000,451045248)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_20_1 : Tested law f2_20 high2 f2_20.right := by
  refine tested [(0,0,691045248), (0,160000000,531045248), (80000000,0,611045248), (80000000,160000000,451045248)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_21_0 : Tested law f2_21 low2 f2_21.left := by
  refine tested [(0,0,737937877), (0,160000000,577937877), (80000000,0,657937877), (80000000,160000000,497937877)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_21_1 : Tested law f2_21 high2 f2_21.right := by
  refine tested [(0,0,737937877), (0,160000000,577937877), (80000000,0,657937877), (80000000,160000000,497937877)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_22_0 : Tested law f2_22 low2 f2_22.left := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_22_1 : Tested law f2_22 high2 f2_22.right := by
  refine tested [(0,0,760000000), (0,160000000,600000000), (80000000,0,680000000), (80000000,160000000,520000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_23_0 : Tested law f2_23 low2 f2_23.left := by
  refine tested [(0,32288422,760000000), (0,160000000,632288422), (32288422,0,760000000), (80000000,0,712288422), (80000000,160000000,552288422)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_23_1 : Tested law f2_23 high2 f2_23.right := by
  refine tested [(0,32288422,760000000), (0,160000000,632288422), (32288422,0,760000000), (80000000,0,712288422), (80000000,160000000,552288422)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_24_0 : Tested law f2_24 low2 f2_24.left := by
  refine tested [(0,57258487,760000000), (0,160000000,657258487), (57258487,0,760000000), (80000000,0,737258487), (80000000,160000000,577258487)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_24_1 : Tested law f2_24 high2 f2_24.right := by
  refine tested [(0,57258487,760000000), (0,160000000,657258487), (57258487,0,760000000), (80000000,0,737258487), (80000000,160000000,577258487)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_25_0 : Tested law f2_25 low2 f2_25.left := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_25_1 : Tested law f2_25 high2 f2_25.right := by
  refine tested [(0,80000000,760000000), (0,160000000,680000000), (80000000,0,760000000), (80000000,160000000,600000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_26_0 : Tested law f2_26 low2 f2_26.left := by
  refine tested [(0,97134781,760000000), (0,160000000,697134781), (80000000,17134781,760000000), (80000000,160000000,617134781)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_26_1 : Tested law f2_26 high2 f2_26.right := by
  refine tested [(0,97134781,760000000), (0,160000000,697134781), (80000000,17134781,760000000), (80000000,160000000,617134781)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_27_0 : Tested law f2_27 low2 f2_27.left := by
  refine tested [(0,112981959,760000000), (0,160000000,712981959), (80000000,32981959,760000000), (80000000,160000000,632981959)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_27_1 : Tested law f2_27 high2 f2_27.right := by
  refine tested [(0,112981959,760000000), (0,160000000,712981959), (80000000,32981959,760000000), (80000000,160000000,632981959)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_28_0 : Tested law f2_28 low2 f2_28.left := by
  refine tested [(0,127771035,760000000), (0,160000000,727771035), (80000000,47771035,760000000), (80000000,160000000,647771035)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_28_1 : Tested law f2_28 high2 f2_28.right := by
  refine tested [(0,127771035,760000000), (0,160000000,727771035), (80000000,47771035,760000000), (80000000,160000000,647771035)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_29_0 : Tested law f2_29 low2 f2_29.left := by
  refine tested [(0,141021844,760000000), (0,160000000,741021844), (80000000,61021844,760000000), (80000000,160000000,661021844)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_29_1 : Tested law f2_29 high2 f2_29.right := by
  refine tested [(0,141021844,760000000), (0,160000000,741021844), (80000000,61021844,760000000), (80000000,160000000,661021844)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_30_0 : Tested law f2_30 low2 f2_30.left := by
  refine tested [(0,153323548,760000000), (0,160000000,753323548), (80000000,73323548,760000000), (80000000,160000000,673323548)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_30_1 : Tested law f2_30 high2 f2_30.right := by
  refine tested [(0,153323548,760000000), (0,160000000,753323548), (80000000,73323548,760000000), (80000000,160000000,673323548)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_,?_⟩ <;> decide +kernel

theorem rows2_31_0 : Tested law f2_31 low2 f2_31.left := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_31_1 : Tested law f2_31 high2 f2_31.right := by
  refine tested [(0,160000000,760000000), (80000000,80000000,760000000), (80000000,160000000,680000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_32_0 : Tested law f2_32 low2 f2_32.left := by
  refine tested [(13949386,160000000,760000000), (80000000,93949386,760000000), (80000000,160000000,693949386)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_32_1 : Tested law f2_32 high2 f2_32.right := by
  refine tested [(13949386,160000000,760000000), (80000000,93949386,760000000), (80000000,160000000,693949386)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_33_0 : Tested law f2_33 low2 f2_33.left := by
  refine tested [(25151081,160000000,760000000), (80000000,105151081,760000000), (80000000,160000000,705151081)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_33_1 : Tested law f2_33 high2 f2_33.right := by
  refine tested [(25151081,160000000,760000000), (80000000,105151081,760000000), (80000000,160000000,705151081)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_34_0 : Tested law f2_34 low2 f2_34.left := by
  refine tested [(35479031,160000000,760000000), (80000000,115479031,760000000), (80000000,160000000,715479031)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_34_1 : Tested law f2_34 high2 f2_34.right := by
  refine tested [(35479031,160000000,760000000), (80000000,115479031,760000000), (80000000,160000000,715479031)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_35_0 : Tested law f2_35 low2 f2_35.left := by
  refine tested [(45337778,160000000,760000000), (80000000,125337778,760000000), (80000000,160000000,725337778)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_35_1 : Tested law f2_35 high2 f2_35.right := by
  refine tested [(45337778,160000000,760000000), (80000000,125337778,760000000), (80000000,160000000,725337778)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_36_0 : Tested law f2_36 low2 f2_36.left := by
  refine tested [(53598071,160000000,760000000), (80000000,133598071,760000000), (80000000,160000000,733598071)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_36_1 : Tested law f2_36 high2 f2_36.right := by
  refine tested [(53598071,160000000,760000000), (80000000,133598071,760000000), (80000000,160000000,733598071)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_37_0 : Tested law f2_37 low2 f2_37.left := by
  refine tested [(60565546,160000000,760000000), (80000000,140565546,760000000), (80000000,160000000,740565546)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_37_1 : Tested law f2_37 high2 f2_37.right := by
  refine tested [(60565546,160000000,760000000), (80000000,140565546,760000000), (80000000,160000000,740565546)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_38_0 : Tested law f2_38 low2 f2_38.left := by
  refine tested [(66324993,160000000,760000000), (80000000,146324993,760000000), (80000000,160000000,746324993)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_38_1 : Tested law f2_38 high2 f2_38.right := by
  refine tested [(66324993,160000000,760000000), (80000000,146324993,760000000), (80000000,160000000,746324993)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_39_0 : Tested law f2_39 low2 f2_39.left := by
  refine tested [(72133951,160000000,760000000), (80000000,152133951,760000000), (80000000,160000000,752133951)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

theorem rows2_39_1 : Tested law f2_39 high2 f2_39.right := by
  refine tested [(72133951,160000000,760000000), (80000000,152133951,760000000), (80000000,160000000,752133951)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  refine ⟨?_,?_,?_⟩ <;> decide +kernel

private theorem rows2_40_0_0 : testAt law f2_40 low2 f2_40.left (75920031,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_40_0_1 : testAt law f2_40 low2 f2_40.left (80000000,155920031,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_40_0_2 : testAt law f2_40 low2 f2_40.left (80000000,160000000,755920031) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows2_40_0 : Tested law f2_40 low2 f2_40.left := by
  refine tested [(75920031,160000000,760000000), (80000000,155920031,760000000), (80000000,160000000,755920031)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_40_0_0,rows2_40_0_1,rows2_40_0_2⟩

private theorem rows2_40_1_0 : testAt law f2_40 high2 f2_40.right (75920031,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_40_1_1 : testAt law f2_40 high2 f2_40.right (80000000,155920031,760000000) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_40_1_2 : testAt law f2_40 high2 f2_40.right (80000000,160000000,755920031) = true := by
  unfold testAt
  refine splitRows 8 (by decide +kernel) ?_
  decide +kernel

theorem rows2_40_1 : Tested law f2_40 high2 f2_40.right := by
  refine tested [(75920031,160000000,760000000), (80000000,155920031,760000000), (80000000,160000000,755920031)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_40_1_0,rows2_40_1_1,rows2_40_1_2⟩

private theorem rows2_41_0_0 : testAt law f2_41 low2 f2_41.left (78000000,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_41_0_1 : testAt law f2_41 low2 f2_41.left (80000000,158000000,760000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_41_0_2 : testAt law f2_41 low2 f2_41.left (80000000,160000000,758000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

theorem rows2_41_0 : Tested law f2_41 low2 f2_41.left := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_41_0_0,rows2_41_0_1,rows2_41_0_2⟩

private theorem rows2_41_1_0 : testAt law f2_41 high2 f2_41.right (78000000,160000000,760000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_41_1_1 : testAt law f2_41 high2 f2_41.right (80000000,158000000,760000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

private theorem rows2_41_1_2 : testAt law f2_41 high2 f2_41.right (80000000,160000000,758000000) = true := by
  unfold testAt
  refine splitRows 4 (by decide +kernel) ?_
  refine splitRows 4 (by decide +kernel) ?_
  decide +kernel

theorem rows2_41_1 : Tested law f2_41 high2 f2_41.right := by
  refine tested [(78000000,160000000,760000000), (80000000,158000000,760000000), (80000000,160000000,758000000)] (by decide +kernel) ?_
  simp only [List.all_cons,List.all_nil,Bool.and_eq_true,and_true]
  exact ⟨rows2_41_1_0,rows2_41_1_1,rows2_41_1_2⟩


end
end N18.Triple
