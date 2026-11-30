import RealCubeOutside

namespace RealCube
noncomputable section
open scoped Classical

def cappedCost (t : ℕ) := [0,15,23,31,35,43,58,66][t]?.getD 0
private theorem caps : ∀ i : Fin 6, ∀ t : Fin 8, (i:ℕ)+t≤7 →
    cappedCost ((i:ℕ)+t) ≤ fee 2 i + cappedCost t := by decide +kernel

private theorem capped_sum {α : Type} (T : Finset α) (n : α→ℕ) (small : ∀ z∈T,n z≤5)
    (tot : ∑ z∈T,n z≤7) : cappedCost (∑ z∈T,n z) ≤ ∑ z∈T,fee 2 (n z) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [cappedCost]
  | @insert i T hm ih =>
    rw [Finset.sum_insert hm] at tot ⊢
    rw [Finset.sum_insert hm]
    have sh := small i (Finset.mem_insert_self ..)
    have other := ih (fun z hz => small z (Finset.mem_insert_of_mem hz)) (by omega)
    have one := caps ⟨n i,by omega⟩ ⟨∑ z∈T,n z,by omega⟩ tot
    change cappedCost (n i+∑ z∈T,n z) ≤ fee 2 (n i) + cappedCost (∑ z∈T,n z) at one
    omega

theorem base_vertex (d : ℕ) (h : ℝ) (x : Point d) : x∈vertices d h x := by
  induction d with
  | zero => simp [vertices]
  | succ d ih => exact Finset.mem_product.mpr ⟨by simp,ih _⟩

theorem cell_total (S : Host) (h : ℝ) {Z : Finset (Fin 4 → ℝ)}
    (maps : ∀ x∈S,residue 4 h x ∈ Z) : ∑ z∈Z,(cell S h z).card=S.card :=
  (Finset.card_eq_sum_card_fiberwise (f:=residue 4 h) maps).symm

theorem cell_nonempty {S : Host} {h : ℝ} {z} (hz : z∈S.image (residue 4 h)) : 1≤(cell S h z).card := by
  obtain ⟨x,hx,eq⟩ := Finset.mem_image.mp hz
  exact Finset.card_pos.mpr ⟨x,Finset.mem_filter.mpr ⟨hx,eq⟩⟩

/-- Seven cubes and a nonintegral side require six of the seven in a single
lattice coset. The finite certificate uses only their seven anchors. -/
theorem rich_cell {S A : Host} {h : ℝ} (hh : 0<h) (cov : expansion 4 h A ⊆ S)
    (hs : S.card≤81) (ha : 7≤A.card) (occupied : 16≤(S.image (residue 4 h)).card) :
    ∃ z, 6≤(cell A h z).card := by
  by_contra! no
  obtain ⟨B,bs,bc⟩ := Finset.exists_subset_card_eq ha
  let Z := S.image (residue 4 h)
  let n (z : Fin 4 → ℝ) := (cell B h z).card
  have sub : expansion 4 h B ⊆ S := by
    intro x hx
    obtain ⟨b,hb,v⟩ := Finset.mem_biUnion.mp hx
    exact cov (Finset.mem_biUnion.mpr ⟨b,bs hb,v⟩)
  have sn : ∑ z∈Z,n z=7 := (cell_total B h (fun x hx => Finset.mem_image_of_mem _
    (sub (Finset.mem_biUnion.mpr ⟨x,hx,base_vertex 4 h x⟩)))).trans bc
  have small (z) (_ : z∈Z) : n z ≤ 5 := by
    have ub := Finset.card_le_card (Finset.filter_subset_filter (fun x => residue 4 h x=z) bs)
    change n z ≤ (cell A h z).card at ub
    have := no z
    omega
  have pay := capped_sum Z n small sn.le
  rw [sn] at pay
  change 66 ≤ ∑ z∈Z,fee 2 (n z) at pay
  have localBound (z) (hz : z∈Z) : 1 + fee 2 (n z) ≤ (cell S h z).card := by
    have live := cell_nonempty hz
    by_cases empty : n z=0
    · simpa only [empty,fee,if_pos rfl,Nat.add_zero] using live
    have price := (fixed_scale_bound 4 (by decide) hh (cell B h z)
      (show n z≤18 by have := small z hz;omega)).trans (Finset.card_le_card (expansion_cell hh sub z))
    change RealCube.price 4 (n z) ≤ (cell S h z).card at price
    simp only [fee,if_neg empty]; omega
  have agg := Finset.sum_le_sum localBound
  have sumS : ∑ z∈Z,(cell S h z).card = S.card := cell_total S h (fun _ hx => Finset.mem_image_of_mem _ hx)
  simp only [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.mul_one,sumS] at agg
  change Z.card + (∑ z∈Z,fee 2 (n z)) ≤ S.card at agg
  change 16≤Z.card at occupied
  omega

/-- Beyond one or two prescribed cosets, at least one host point is needed
in each remaining occupied coset. -/
theorem cells_plus_remaining {S : Host} {h : ℝ} (T : Finset (Fin 4 → ℝ))
    (occupied : 16≤(S.image (residue 4 h)).card) :
    (∑ z∈T,(cell S h z).card) + (16-T.card) ≤ S.card := by
  let Z := S.image (residue 4 h)
  let H := T ∪ Z
  have total : ∑ z∈H,(cell S h z).card=S.card :=
    cell_total S h (fun _ hx => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx))
  have diff : H \ T = Z \ T := by ext z; simp [H]; tauto
  have cost := Finset.sum_le_sum (s:=Z \ T) (fun z hz => cell_nonempty (Finset.mem_sdiff.mp hz).1)
  simp only [Finset.sum_const,nsmul_eq_mul,Nat.mul_one] at cost
  change (Z \ T).card ≤ ∑ z∈Z \ T,(cell S h z).card at cost
  have sum := Finset.sum_sdiff (f:=fun z => (cell S h z).card) (show T⊆H from Finset.subset_union_left)
  rw [diff,total] at sum
  change (∑ z∈Z \ T,(cell S h z).card)+(∑ z∈T,(cell S h z).card)=S.card at sum
  have lower := Finset.le_card_sdiff T Z
  change 16≤Z.card at occupied
  omega

end
end RealCube
