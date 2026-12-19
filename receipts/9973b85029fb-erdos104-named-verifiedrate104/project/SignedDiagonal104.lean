import GreedyCenter

/-! Small omitted mass controls the whole centered defect including the
diagonal. A single distinct neighbor per row suffices; no uniform bound
on any individual omitted height is assumed. -/
namespace Erdos104.Anchor.G2
open Erdos104Greedy Finset
open scoped Classical RealInnerProductSpace
noncomputable section
variable {α H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (v:α→H) (L:α→ℝ) {R:ℝ} {W:Finset α}

private theorem one_neighbor (i j:α) (pi:0≤L i) (pj:0≤L j)
    (hi:‖v i‖^2≤R) (hj:‖v j‖^2≤R) (off:0≤defect v L i j) :
    |defect v L i i|≤2*defect v L i j+R := by
  have sq : 0≤⟪v i-v j,v i-v j⟫ := by
    rw [real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  rw [inner_sub_left,inner_sub_right,inner_sub_right,real_inner_comm (v i) (v j),
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at sq
  rw [abs_le]
  unfold defect at off ⊢
  rw [real_inner_self_eq_norm_sq]
  exact ⟨by linarith only [off,hi,pi],by linarith only [sq,hj,pj]⟩

theorem diagonal [DecidableEq α] (n:2≤W.card)
    (lp:∀i∈W,0≤L i) (hp:∀i∈W,‖v i‖^2≤R)
    (nn:∀i∈W,∀j∈W,i≠j→0≤defect v L i j) :
    (∑ i∈W,∑ j∈W,|defect v L i j|) ≤
      3*(∑ ij∈(W ×ˢ W).filter (fun p=>p.1≠p.2),defect v L ij.1 ij.2)+W.card*R := by
  let a:=fun i j=>if i≠j then defect v L i j else 0
  have line (i:α) (hi:i∈W) :
      |defect v L i i| ≤ 2*(∑j∈W,a i j)+R := by
    obtain ⟨j,hj,ne⟩:=exists_mem_ne (s:=W) n i
    have bound (k:α) (hk:k∈W):0≤a i k:=by
      unfold a
      split
      · exact nn i hi k hk (by assumption)
      exact le_rfl
    have z:=single_le_sum bound hj
    rw [show a i j=defect v L i j from if_pos ne.symm] at z
    exact (one_neighbor v L i j (lp _ hi) (lp _ hj) (hp _ hi) (hp _ hj)
      (nn _ hi _ hj ne.symm)).trans (add_le_add (mul_le_mul_of_nonneg_left z (by norm_num)) le_rfl)
  have h:=sum_le_sum line
  rw [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at h
  rw [absolute_total W v L nn,sum_filter,sum_product]
  unfold a at h
  linarith only [h]

end
end Erdos104.Anchor.G2
#print axioms Erdos104.Anchor.G2.diagonal