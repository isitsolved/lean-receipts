import Frankl78.QuadBlockV49

/-! On nine active coordinates, the rank excess above four pays for all
four-set pairs whose union is outside B. Each coatom in B pays for at most
seventy pairs. A union of two four-sets cannot be the nine-point top. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_quad_cost_v49 (R : Root F) (hn : (activeGround F).card=9)
    (B : Family α) (hb : B ⊆ F.erase ∅) (h8 : ∀ A∈B, 8≤A.card)
    {m : ℕ} (hc : B.card+m=10) (hr : crownRankSum B+8*m=81) :
    let G := (F.erase ∅) \ B
    let b := (G.filter (fun A => A.card=4)).card
    let E := ∑ A∈G, (A.card-4)
    let N := (G.filter (fun A => 5 ≤ A.card)).card
    b^2 ≤ 47*E + 70*(9-m) + b ∧
    b^2 + 50*N ≤ 70*E + 70*(9-m) + b := by
  let S := F.erase (∅ : Finset α)
  let G := S \ B
  let f := quadBlockV49 G
  have sub : G ⊆ F := Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _)
  have hd : ∀ A∈S,∀ D∈S,A≠D→Disjoint (f A) (f D) := by
    intro A hA D hD hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hpair : S.biUnion f=quadPairsV49 G := by
    ext p
    constructor
    · intro hp
      obtain ⟨A,hA,hp⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      have hpp := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨ha,h4⟩ := Finset.mem_filter.mp hpp.1
      obtain ⟨hd,_⟩ := Finset.mem_filter.mp hpp.2
      have hR := R.minimal.1.1 p.1 (sub ha) p.2 (sub hd)
      have hU : p.1 ∪ p.2 ∈ S := by
        have hlo := Finset.card_le_card (show p.1 ⊆ p.1 ∪ p.2 from Finset.subset_union_left)
        apply Finset.mem_erase.mpr
        refine ⟨?_,hR⟩
        intro he
        rw [he,Finset.card_empty] at hlo
        omega
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hU,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hblocks := crown_disjoint_blocks_v22 S f hd
  rw [hpair] at hblocks
  have hsplit : (∑ A∈G,(f A).card) + (∑ A∈B,(f A).card) = (quadPairsV49 G).card :=
    (Finset.sum_sdiff hb).trans hblocks.symm
  have hG : (∑ A∈G,(f A).card) ≤ 47*(∑ A∈G, (A.card-4)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro A _
    have h : (f A).card ≤ quadCapV49 A.card := quad_block_bound_v49 G A
    unfold quadCapV49 at h
    split_ifs at h <;> omega
  have hB : (∑ A∈B,(f A).card) ≤ 70*(9-m) := by
    have hs : (∑ A∈B, ((f A).card + 70*A.card)) ≤ (∑ _A∈B, (630 : ℕ)) := by
      apply Finset.sum_le_sum
      intro A hA
      have hi := Finset.card_le_card (crown_member_ground (Finset.mem_erase.mp (hb hA)).2)
      have hlo := h8 A hA
      have h : (f A).card ≤ quadCapV49 A.card := quad_block_bound_v49 G A
      unfold quadCapV49 at h
      split_ifs at h <;> omega
    rw [Finset.sum_add_distrib, ←Finset.mul_sum, Finset.sum_const, nsmul_eq_mul, Nat.cast_id] at hs
    unfold crownRankSum at hr
    omega
  have hN : (∑ A∈G,(f A).card) + 50*(G.filter (fun A => 5 ≤ A.card)).card ≤
      70*(∑ A∈G, (A.card-4)) := by
    have hs : (∑ A∈G, ((f A).card + (if 5 ≤ A.card then 50 else 0))) ≤
        ∑ A∈G, 70*(A.card-4) := by
      apply Finset.sum_le_sum
      intro A _
      have h : (f A).card ≤ quadCapV49 A.card := quad_block_bound_v49 G A
      unfold quadCapV49 at h
      split_ifs at h ⊢ <;> omega
    rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←Finset.sum_filter] at hs
    simpa [Nat.mul_comm] using hs
  have hp := quad_pair_count_v49 G
  change (quadRowsV49 G).card^2 ≤ 47*(∑ A∈G, (A.card-4)) + 70*(9-m) + (quadRowsV49 G).card ∧
    (quadRowsV49 G).card^2 + 50*(G.filter (fun A => 5 ≤ A.card)).card ≤
      70*(∑ A∈G, (A.card-4)) + 70*(9-m) + (quadRowsV49 G).card
  omega

#print axioms root_quad_cost_v49
end Frankl78
