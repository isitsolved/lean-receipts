import Frankl78.MatchingProjection

/-! V25: actual matching crown reduction, not a replay oracle.
All four residual populations count physical members before taking complements.
-/
namespace Frankl78
set_option maxHeartbeats 2500000
open scoped Classical
open scoped BigOperators
variable {α : Type*} [DecidableEq α]

noncomputable def actualResidualV25 (F : Family α) : Family α := F \ actualCrownV23 F
noncomputable def crownLeftV25 (F : Family α) (z y : α) : Family α := by
  classical exact (actualResidualV25 F).filter (fun T => z∈T ∧ y∉T)
noncomputable def crownRightV25 (F : Family α) (z y : α) : Family α := by
  classical exact (actualResidualV25 F).filter (fun T => y∈T ∧ z∉T)
noncomputable def crownJointV25 (F : Family α) (z y : α) : Family α := by
  classical exact (actualResidualV25 F).filter (fun T => z∈T ∧ y∈T)
noncomputable def crownTailV25 (F : Family α) (z y : α) : Family α := by
  classical exact (actualResidualV25 F).filter (fun T => z∉T ∧ y∉T)

/-- Exact residual cardinality and frequency after removing the real crown. -/
theorem actual_residual_card_v25 {F : Family α} (R : Root F) :
    (actualResidualV25 F).card+(activeGround F).card+1=F.card := by
  have h := Finset.card_sdiff_add_card_eq_card (root_actual_crown_subset_v23 R)
  rw [root_actual_crown_card_v23 R] at h
  change (actualResidualV25 F).card+((activeGround F).card+1)=F.card at h
  omega

theorem actual_residual_freq_v25 {F : Family α} (R : Root F) {x : α}
    (hx : x∈activeGround F) :
    freq (actualResidualV25 F) x+(activeGround F).card=
      freq F x+(impSuccV23 F x).card := by
  have h := freq_sdiff_exact_v8 (root_actual_crown_subset_v23 R) x
  have hc := root_crown_freq_v23 R hx
  change freq (actualResidualV25 F) x+freq (actualCrownV23 F) x=freq F x at h
  omega

theorem actual_residual_partition_v25 (F : Family α) (z y : α) :
    (actualResidualV25 F).card=(crownLeftV25 F z y).card+
      (crownRightV25 F z y).card+(crownJointV25 F z y).card+(crownTailV25 F z y).card ∧
    freq (actualResidualV25 F) z=(crownLeftV25 F z y).card+(crownJointV25 F z y).card ∧
    freq (actualResidualV25 F) y=(crownRightV25 F z y).card+(crownJointV25 F z y).card := by
  classical
  let G := actualResidualV25 F
  let P := crownLeftV25 F z y
  let Q := crownRightV25 F z y
  let D := crownJointV25 F z y
  let T := crownTailV25 F z y
  have hpart : G=(P∪D)∪(Q∪T) := by
    ext A
    simp only [P,Q,D,T,crownLeftV25,crownRightV25,crownJointV25,crownTailV25,
      G,Finset.mem_filter,Finset.mem_union]
    tauto
  have hp : Disjoint P D := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    exact (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hB).2.2
  have hq : Disjoint Q T := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    exact (Finset.mem_filter.mp hB).2.2 (Finset.mem_filter.mp hA).2.1
  have hpt : Disjoint (P∪D) (Q∪T) := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    simp only [P,Q,D,T,crownLeftV25,crownRightV25,crownJointV25,crownTailV25,
      Finset.mem_filter,Finset.mem_union] at hA hB
    tauto
  have hz : column G z=P∪D := by
    ext A
    simp only [column,P,D,crownLeftV25,crownJointV25,G,Finset.mem_filter,Finset.mem_union]
    tauto
  have hy : column G y=Q∪D := by
    ext A
    simp only [column,Q,D,crownRightV25,crownJointV25,G,Finset.mem_filter,Finset.mem_union]
    tauto
  have hqd : Disjoint Q D := by
    apply Finset.disjoint_left.mpr
    intro A hA hB
    exact (Finset.mem_filter.mp hA).2.2 (Finset.mem_filter.mp hB).2.1
  change G.card=P.card+Q.card+D.card+T.card ∧ freq G z=P.card+D.card ∧ freq G y=Q.card+D.card
  have hc := congrArg Finset.card hpart
  rw [Finset.card_union_of_disjoint hpt,Finset.card_union_of_disjoint hp,
    Finset.card_union_of_disjoint hq] at hc
  refine ⟨by omega,?_,?_⟩
  · unfold freq; rw [hz,Finset.card_union_of_disjoint hp]
  · unfold freq; rw [hy,Finset.card_union_of_disjoint hqd]

/-- A missing label omits x iff it is x or a successor of x. -/
theorem actual_crown_miss_v25 {F : Family α} {x v : α} (hx : x∈activeGround F) :
    x∉absenceV23 F v ↔ v∈insert x (impSuccV23 F x) := by
  classical
  simp only [absenceV23,Finset.mem_sdiff,missing_mem_v23,Finset.mem_insert,mem_impSucc_v23]
  constructor
  · intro h
    have hm : x=v ∨ (x∈activeGround F ∧ ProperImpliesV23 F x v) := by tauto
    rcases hm with he|⟨_,hi⟩
    · exact Or.inl he.symm
    · have hv : v∈activeGround F := by
        obtain ⟨A,hA,hxA⟩ := mem_activeGround.mp hx
        exact mem_activeGround.mpr ⟨A,hA,hi.2 A hA hxA⟩
      exact Or.inr ⟨hv,hi⟩
  · intro h
    intro hn
    rcases h with he|⟨_,hi⟩
    · exact hn.2 (Or.inl he.symm)
    · exact hn.2 (Or.inr ⟨hx,hi⟩)

/-- The least-frequency coordinate has no proper predecessor. -/
theorem root_crown_z_no_pred_v25 {F : Family α} (R : Root F) : impPredV23 F R.z=∅ := by
  classical
  apply Finset.eq_empty_iff_forall_not_mem.mpr
  intro p hp
  obtain ⟨hp,hi⟩ := mem_impPred_v23.mp hp
  have h := root_imp_gap_v23 R (mem_activeGround.mp hp) hi
  have hm := R.zLeast p (mem_activeGround.mp hp)
  omega

/-- All actual crown members missing z carry the chosen varying nonsource y.
The omitted label sets are disjoint because y has no successor and is not a successor of z. -/
theorem root_crown_zfree_y_v25 {F : Family α} (R : Root F) {y : α}
    (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0) :
    ∀ T∈actualCrownV23 F,R.z∉T→y∈T := by
  classical
  have hz := mem_activeGround.mpr R.zActive
  have hyG := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
  have hyz := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).1
  have hys : y∉impSuccV23 F R.z := by
    rw [source_common_eq_v23 R.zActive]
    exact (Finset.mem_sdiff.mp hy).2
  have hyE : impSuccV23 F y=∅ := Finset.card_eq_zero.mp hy0
  intro T hT hn
  rcases Finset.mem_insert.mp hT with he|he
  · exact False.elim (hn (he.symm ▸ hz))
  · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp he
    have hzv := (actual_crown_miss_v25 hz).mp hn
    apply Classical.byContradiction; intro hny
    have hyv := (actual_crown_miss_v25 hyG).mp hny
    simp [hyE] at hyv
    rw [hyv] at hzv
    exact (Finset.mem_insert.mp hzv).elim hyz hys

/-- The exact lower frequency of y, including the linked-crown correction. -/
theorem root_crown_lower_y_v25 {F : Family α} (R : Root F) {y : α}
    (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0) :
    freq (lower F R.z) y=(crownRightV25 F R.z y).card+1+R.j := by
  classical
  let C := actualCrownV23 F
  let W := C.filter (fun T=>R.z∉T)
  let Q := crownRightV25 F R.z y
  have hz := mem_activeGround.mpr R.zActive
  have hc := root_actual_crown_card_v23 R
  have hf := root_crown_freq_v23 R hz
  rw [source_common_eq_v23 R.zActive] at hf
  change freq C R.z+R.j=(activeGround F).card at hf
  have hp := Finset.card_filter_add_card_filter_not (s:=C) (fun T=>R.z∈T)
  change freq C R.z+W.card=C.card at hp
  have hW : W.card=1+R.j := by dsimp only [C] at hp hf; omega
  have he : column (lower F R.z) y=Q∪W := by
    ext A
    simp only [column,lower,Q,crownRightV25,actualResidualV25,W,C,
      Finset.mem_filter,Finset.mem_sdiff,Finset.mem_union]
    constructor
    · rintro ⟨⟨hF,hzA⟩,hyA⟩
      by_cases h : A∈actualCrownV23 F
      · exact Or.inr ⟨h,hzA⟩
      · exact Or.inl ⟨⟨hF,h⟩,hyA,hzA⟩
    · rintro (⟨⟨hF,_⟩,hyA,hzA⟩|⟨hC,hzA⟩)
      · exact ⟨⟨hF,hzA⟩,hyA⟩
      · exact ⟨⟨root_actual_crown_subset_v23 R hC,hzA⟩,
          root_crown_zfree_y_v25 R hy hy0 A hC hzA⟩
  have hd : Disjoint Q W := by
    apply Finset.disjoint_left.mpr
    intro T hT hW
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hT).1).2 (Finset.mem_filter.mp hW).1
  unfold freq
  rw [he,Finset.card_union_of_disjoint hd,hW]
  rw [←Nat.add_assoc]

/-- If j=1 the sole common bit has exactly g lower hits and all h upper hits. -/
theorem root_crown_common_freq_v25 {F : Family α} (R : Root F) {q : α}
    (hJ : rootCommon F R.z={q}) : freq F q=R.h+R.g := by
  classical
  have hq : q∈rootCommon F R.z := by rw [hJ]; simp
  have hq' := root_common_mem.mp hq
  have hU : column (upper F R.z) q=upper F R.z := by
    ext T
    simp only [column,Finset.mem_filter]
    exact ⟨And.left,fun h=>⟨h,hq'.2.2 T h⟩⟩
  have hg : fullTrace (lower F R.z) (rootCommon F R.z)=column (lower F R.z) q := by
    rw [hJ]
    ext T
    simp [fullTrace,column]
  have hgl : R.g=freq (lower F R.z) q := by rw [Root.g,hg]; rfl
  have hhu : freq (upper F R.z) q=R.h := by simp [freq,hU,Root.h]
  have hf := lower_upper_freq_identity F hq'.1
  omega

/-- Section 9.1 scalar entrance, on physical residual populations for any r.
Use g=0 in the ordinary/modified branch, g=R.g only in the linked branch. -/
theorem root_crown_scalar_v25 {F : Family α} (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h)
    {y : α} (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0)
    (hhalf : (lower F R.z).card≤2*freq (lower F R.z) y) :
    CrownScalar R.k R.j (activeGround F).card (crownJointV25 F R.z y).card R.h
      (if R.j=0 then 0 else R.g) (freq F y) (crownLeftV25 F R.z y).card
      (crownRightV25 F R.z y).card (crownTailV25 F R.z y).card := by
  classical
  have hzG := mem_activeGround.mpr R.zActive
  have hyG := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hy).1).2
  have hdim := root_n_identity R
  have hpart := actual_residual_partition_v25 F R.z y
  have hc := actual_residual_card_v25 R
  have hz := actual_residual_freq_v25 R hzG
  rw [source_common_eq_v23 R.zActive,←(upper_card F R.z)] at hz
  change freq (actualResidualV25 F) R.z+(activeGround F).card=R.h+R.j at hz
  have hyf := actual_residual_freq_v25 R hyG
  rw [hy0,Nat.add_zero] at hyf
  have hyL := root_crown_lower_y_v25 R hy hy0
  have hAc := root_lower_card R
  have hm := R.size
  have hw := R.zLeast y (mem_activeGround.mp hyG)
  rw [←(upper_card F R.z)] at hw
  have hcap := root_cap R y
  have hbound := R.kBound
  refine ⟨hbound,hj,hn,?_,hw,hcap,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · by_cases h0 : R.j=0
    · simp [h0]
    · have h1 : R.j=1 := by omega
      obtain ⟨t,ht⟩ := root_common_slack R (by omega)
      have hg := root_g_ge_five R
      simp only [h0,if_false]
      exact ⟨hg,by omega⟩
  · omega
  · omega
  · omega

#print axioms root_crown_scalar_v25
end Frankl78
