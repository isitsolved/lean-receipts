import Frankl78.CrownTail
import Frankl78.SmallGroundV48

/-! Ordered pairs of triples have nonempty union of rank at most six.
Thus the block bound still applies after deleting any prescribed high ranks. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem root_triple_cost_v48 (R : Root F) (B : Family α)
    (hb : B ⊆ F.erase ∅) (h7 : ∀ A ∈ B, 7 ≤ A.card) :
    ∃ C : ℕ, 8*R.k + crownRankSum B ≤ crownRankSum F + 4*B.card + C ∧
      C^2 + 15*crownRankSum B + 15*(6*R.k) ≤ 15*crownRankSum F + 45*B.card + C := by
  let S := F.erase (∅ : Finset α)
  let G := S \ B
  have sub : G ⊆ S := Finset.sdiff_subset
  have subF : G ⊆ F := Finset.Subset.trans sub (Finset.erase_subset _ _)
  have small : ∀ T ∈ G, 3 ≤ T.card := by
    intro T hT
    obtain ⟨hne,hf⟩ := Finset.mem_erase.mp (sub hT)
    exact root_nonempty_rank_three R hf hne
  have hc : S.card + 1 = F.card := Finset.card_erase_add_one R.emptyMember
  have hr : crownRankSum S = crownRankSum F := by
    simpa [crownRankSum,S] using Finset.sum_erase_add F Finset.card R.emptyMember
  have hsize := R.size
  have eq : G.card + B.card = S.card := Finset.card_sdiff_add_card_eq_card hb
  have hsum : crownRankSum G + crownRankSum B = crownRankSum S := Finset.sum_sdiff hb
  have h4 := crown_rank_sum_minima small
  change 4*G.card ≤ crownRankSum G + (crownTriplesV22 G).card at h4
  refine ⟨(crownTriplesV22 G).card, by omega, ?_⟩
  let f := crownTripleBlockV22 G
  have hfdis : ∀ A∈G,∀ D∈G,A≠D→Disjoint (f A) (f D) := by
    intro A hA D hD hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hpair : G.biUnion f=crownOrderedPairsV22 G := by
    ext p
    constructor
    · intro hp
      obtain ⟨A,hA,hp⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      have hpp := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨ha,h3⟩ := Finset.mem_filter.mp hpp.1
      obtain ⟨hd,hd3⟩ := Finset.mem_filter.mp hpp.2
      have hR := R.minimal.1.1 p.1 (subF ha) p.2 (subF hd)
      have hU : p.1 ∪ p.2 ∈ G := by
        have hu := Finset.card_union_add_card_inter p.1 p.2
        have hlo := Finset.card_le_card (show p.1 ⊆ p.1 ∪ p.2 from Finset.subset_union_left)
        apply Finset.mem_sdiff.mpr
        refine ⟨Finset.mem_erase.mpr ⟨?_,hR⟩,?_⟩
        · intro he
          rw [he,Finset.card_empty] at hlo
          omega
        · intro h
          have := h7 _ h
          omega
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hU,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hblocks := crown_disjoint_blocks_v22 G f hfdis
  rw [hpair] at hblocks
  have hcap : (crownOrderedPairsV22 G).card + 45*G.card ≤ 15*crownRankSum G := by
    have hrs : (∑ A∈G, ((f A).card + 45)) ≤ ∑ A∈G, 15*A.card := by
      apply Finset.sum_le_sum
      intro A hA
      have h : (f A).card ≤ 15*(A.card-3) := crown_triple_block_bound_v22 G A
      have := small A hA
      omega
    rw [Finset.sum_add_distrib, ←Finset.mul_sum, ←hblocks] at hrs
    simpa [crownRankSum, Nat.mul_comm] using hrs
  have hp := crown_ordered_pair_count_v22 G
  omega

#print axioms root_triple_cost_v48
end Frankl78
