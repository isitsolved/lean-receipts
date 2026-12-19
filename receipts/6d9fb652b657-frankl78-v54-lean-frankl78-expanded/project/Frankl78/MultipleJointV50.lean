import Frankl78.RankBridgeV50
namespace Frankl78
open CrownDomain48
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_joint_mem_v50 (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h)
    {y : α} (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0)
    (hhalf : (lower F R.z).card≤2*freq (lower F R.z) y)
    (hpos : 1≤(crownJointV25 F R.z y).card) :
    anchorKey R y ∈ Rank50.remaining := by
  have H := root_crown_scalar_v25 R hn hj hl hy hy0 hhalf
  obtain ⟨hm,he⟩ := Rank49.actual_key R hpos H
  refine (Rank50.remaining_iff _).mpr ⟨(Rank49.remaining_iff _).mpr ⟨hm,?_⟩,?_⟩
  · intro hc
    obtain ⟨hr,hcheck⟩ := Rank49.covered_sound hc
    rw [he] at hcheck
    exact root_single_joint_rank_impossible_v27 R hn hj hl hy hy0 hhalf hr hcheck
  · intro hc
    obtain ⟨hr,hcheck⟩ := Rank50.covered_sound hc
    rw [he] at hcheck
    exact Rank50.impossible R hn hj hl hy hy0 hhalf hr hcheck

theorem root_joint_ge_two_v50 (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h)
    {y : α} (hy : y∈rootVarying F R.z) (hy0 : (impSuccV23 F y).card=0)
    (hhalf : (lower F R.z).card≤2*freq (lower F R.z) y) :
    2≤(crownJointV25 F R.z y).card := by
  have hpos : 1≤(crownJointV25 F R.z y).card := by
    by_contra! h
    exact root_actual_zero_joint_impossible_v25 R hn hj hl hy hy0 hhalf (by omega)
  have hm := root_joint_mem_v50 R hn hj hl hy hy0 hhalf hpos
  by_contra! h
  have hr : joint (anchorKey R y) = 1 := show (crownJointV25 F R.z y).card=1 by omega
  have hh : anchorKey R y ∈ Rank50.remaining.filter (fun x=>joint x == 1) :=
    List.mem_filter.mpr ⟨hm,beq_iff_eq.mpr hr⟩
  rw [eq_of_beq Rank50.remaining_one] at hh
  exact List.not_mem_nil hh

theorem root_multiple_joint_v50 (R : Root F)
    (hn : 13≤(activeGround F).card) (hj : R.j≤1) (hl : 2*R.d+8≤R.h) :
    ∃ y∈rootVarying F R.z,(impSuccV23 F y).card=0 ∧
      (lower F R.z).card≤2*freq (lower F R.z) y ∧
      2≤(crownJointV25 F R.z y).card ∧ anchorKey R y ∈ Rank50.remaining := by
  obtain ⟨y,hy,hz,hhalf,hpos,_⟩ := root_crown_positive_v25 R hn hj hl
  exact ⟨y,hy,hz,hhalf,root_joint_ge_two_v50 R hn hj hl hy hz hhalf,
    root_joint_mem_v50 R hn hj hl hy hz hhalf hpos⟩

def MultipleJointResidualV50 (α : Type*) [DecidableEq α] : Prop :=
  ∀ (F : Family α) (R : Root F),13≤(activeGround F).card → R.j≤1 → 2*R.d+8≤R.h →
    ∀ y∈rootVarying F R.z,(impSuccV23 F y).card=0 →
      (lower F R.z).card≤2*freq (lower F R.z) y → 2≤(crownJointV25 F R.z y).card →
      anchorKey R y ∈ Rank50.remaining → False

theorem multi_to_previous_v50 (O : MultipleJointResidualV50 α) : Rank49.CrownResidual α := by
  apply Rank50.to_previous
  intro F R hn hj hl y hy hy0 hhalf _ _ hm _
  exact O F R hn hj hl y hy hy0 hhalf (root_joint_ge_two_v50 R hn hj hl hy hy0 hhalf) hm

#print axioms root_multiple_joint_v50
#print axioms multi_to_previous_v50
end Frankl78
