import AllRealCube

namespace RealCube
noncomputable section
open scoped Classical

theorem expansion_cell {S A : Host} {k : ℝ} (hk : 0<k) (cov : expansion 4 k A ⊆ S) (z) :
    expansion 4 k (cell A k z) ⊆ cell S k z := by
  have step : integralStep k k := ⟨1,by simp [div_self hk.ne']⟩
  intro x hx
  obtain ⟨a,ha,v⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨hm,eq⟩ := Finset.mem_filter.mp ha
  exact Finset.mem_filter.mpr ⟨cov (Finset.mem_biUnion.mpr ⟨a,hm,v⟩),(residue_constant 4 step v).trans eq⟩

/-- If a second side exceeds twice the reference side, a group of b cubes of
that side requires at least F(b)-4 host points beyond all the small vertices. -/
theorem outside_large_group (S A B : Host) {h k : ℝ} (hh : 0<h) (hk : 2*h<k)
    (cov : expansion 4 h A ⊆ S) (other : expansion 4 k B ⊆ S)
    (hs : S.card≤81) (bh : B.card≤16) (live : 0<B.card) :
    price 4 B.card ≤ (S \ expansion 4 h A).card + 4 := by
  let U := expansion 4 h A
  let V := S \ U
  let Z := B.image (residue 4 k)
  let n (z : Fin 4 → ℝ) := (cell B k z).card
  obtain ⟨a,ha⟩ := Finset.card_pos.mp live
  have one : vertices 4 k a ⊆ S := fun _ hx => other (Finset.mem_biUnion.mpr ⟨a,ha,hx⟩)
  have ub : U.card≤69 := (large_cube_restriction hh hk A S a cov one hs).1
  have sumN : ∑ z∈Z,n z = B.card :=
    (Finset.card_eq_sum_card_fiberwise (f:=residue 4 k) (fun x hx => Finset.mem_image_of_mem _ hx)).symm
  have localBound (z) (_ : z∈Z) : fee 5 (n z) ≤ (cell V k z).card := by
    by_cases empty : n z=0
    · simp [empty,fee]
    let W := expansion 4 k (cell B k z)
    have inc : W ⊆ cell S k z := expansion_cell (by linarith) other z
    have paid := fixed_scale_bound 4 (by decide) (by linarith : 0<k) (cell B k z)
      ((Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega : B.card≤18))
    change price 4 (n z) ≤ W.card at paid
    have pack := packing_in_cell hh hk A (W ∩ U) z Finset.inter_subset_right
      (fun x hx => (Finset.mem_filter.mp (inc (Finset.mem_inter.mp hx).1)).2)
    change 16*(W ∩ U).card ≤ U.card at pack
    have out : W \ U ⊆ cell V k z := by
      intro x hx
      obtain ⟨hm,ne⟩ := Finset.mem_sdiff.mp hx
      obtain ⟨ins,eq⟩ := Finset.mem_filter.mp (inc hm)
      exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ins,ne⟩,eq⟩
    have cnt := Finset.card_le_card out
    have sd := Finset.card_sdiff_add_card_inter W U
    simp only [fee,if_neg empty]; omega
  have merged := sum_fee Z n (by decide : 5≤8) (sumN.trans_le bh)
  rw [sumN,fee,if_neg (Nat.ne_of_gt live)] at merged
  have agg := Finset.sum_le_sum localBound
  have sumV : ∑ z∈Z,(cell V k z).card ≤ V.card := by
    let T := Z ∪ V.image (residue 4 k)
    have tot : ∑ z∈T,(cell V k z).card = V.card :=
      (Finset.card_eq_sum_card_fiberwise (f:=residue 4 k)
        (fun x hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))).symm
    rw [← tot]
    exact Finset.sum_le_sum_of_subset (Finset.subset_union_left)
  change price 4 B.card ≤ V.card+4
  omega

theorem outside_pair_cost {α : Type} [DecidableEq α] (S P Q : Finset α)
    (p : P ⊆ S) (q : Q ⊆ S) :
    P.card + Q.card ≤ S.card + (P ∩ Q).card := by
  have bound := Finset.card_le_card (Finset.union_subset p q)
  have eq := Finset.card_union_add_card_inter P Q
  omega

theorem outside_triple_cost {α : Type} [DecidableEq α] (S P Q R : Finset α)
    (p : P ⊆ S) (q : Q ⊆ S) (r : R ⊆ S) :
    P.card + Q.card + R.card ≤ S.card + (P ∩ Q).card + (P ∩ R).card + (Q ∩ R).card := by
  have agg := outside_pair_cost S (P ∪ Q) R (Finset.union_subset p q) r
  have eq := Finset.card_union_add_card_inter P Q
  have sub : (P ∪ Q) ∩ R ⊆ (P ∩ R) ∪ (Q ∩ R) := by
    intro x hx; simpa only [Finset.mem_union,Finset.mem_inter,or_and_right] using hx
  have ub := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  omega

theorem outside_meet {U : Host} {c e : Cube} (p : 0<c.2) (q : 0<e.2) (ne : c.2≠e.2) :
    ((corners c \ U) ∩ (corners e \ U)).card ≤ 1 := by
  apply (Finset.card_le_card _).trans (unequal_inter_card 4 p q ne c.1 e.1)
  exact Finset.inter_subset_inter Finset.sdiff_subset Finset.sdiff_subset

end
end RealCube
