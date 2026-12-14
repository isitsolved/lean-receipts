import Frankl78.QuadBlockV49

/-! The top cannot be the union of two four-sets on ten points.
For a proper crown member, at most seventy ordered pairs are charged
per unit of rank shortfall from nine. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_quad_actual_v49 (R : Root F) (hn : (activeGround F).card=10)
    (B : Family α) (hb : B ⊆ F.erase ∅) (hc : B.card=11)
    {S : ℕ} (hr : crownRankSum B+S=100) (htop : activeGround F∈B) :
    let G := (F.erase ∅) \ B
    let b := (G.filter (fun A => A.card=4)).card
    let E := ∑ A∈G, (A.card-4)
    let N := (G.filter (fun A => 5 ≤ A.card)).card
    b^2 + 50*N ≤ 70*E + 70*S + b := by
  let Y := F.erase (∅ : Finset α)
  let G := Y \ B
  let f := quadBlockV49 G
  have sub : G ⊆ F := Finset.Subset.trans Finset.sdiff_subset (Finset.erase_subset _ _)
  have hd : ∀ A∈Y,∀ D∈Y,A≠D→Disjoint (f A) (f D) := by
    intro A hA D hD hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hpair : Y.biUnion f=quadPairsV49 G := by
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
      have hU : p.1 ∪ p.2 ∈ Y := by
        have hlo := Finset.card_le_card (show p.1 ⊆ p.1 ∪ p.2 from Finset.subset_union_left)
        apply Finset.mem_erase.mpr
        refine ⟨?_,hR⟩
        intro he
        rw [he,Finset.card_empty] at hlo
        omega
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hU,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hblocks := crown_disjoint_blocks_v22 Y f hd
  rw [hpair] at hblocks
  have hsplit : (∑ A∈G,(f A).card) + (∑ A∈B,(f A).card) = (quadPairsV49 G).card :=
    (Finset.sum_sdiff hb).trans hblocks.symm
  have hB : (∑ A∈B,(f A).card) ≤ 70*S := by
    have hs : (∑ A∈B, ((f A).card + 70*A.card)) ≤
        ∑ A∈B, (630 + (if A = activeGround F then 70 else 0) : ℕ) := by
      apply Finset.sum_le_sum
      intro A hA
      have h : (f A).card ≤ quadCapV49 A.card := quad_block_bound_v49 G A
      have hsub := crown_member_ground (Finset.mem_erase.mp (hb hA)).2
      by_cases he : A = activeGround F
      · rw [if_pos he, he, hn]
        rw [he,hn] at h
        change (f (activeGround F)).card ≤ 0 at h
        omega
      · have h9 : A.card≤9 := by
          have hl : A.card < (activeGround F).card :=
            Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,he⟩)
          rw [hn] at hl
          omega
        rw [if_neg he]
        unfold quadCapV49 at h
        split_ifs at h <;> omega
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ←Finset.mul_sum] at hs
    have hi : (∑ A∈B, (if A = activeGround F then 70 else 0 : ℕ))=70 := by simp [htop]
    rw [hi,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hc] at hs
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
  change (quadRowsV49 G).card^2 + 50*(G.filter (fun A => 5 ≤ A.card)).card ≤
      70*(∑ A∈G, (A.card-4)) + 70*S + (quadRowsV49 G).card
  omega

#print axioms root_quad_actual_v49
end Frankl78
