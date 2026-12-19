import Frankl78.QuadBlockV49
import Frankl78.CrownOrdinary

/-! Beyond nine coordinates, no four-set pair reaches a coatom.
The same argument works with any removed family of minimum rank nine. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem ordinary_cut_large_v49 (R : Root F) (hn : 10 ≤ (activeGround F).card)
    (hs : R.k ≤ R.h+4) :
    let U := activeGround F
    let B := ordinaryCrown U
    B ⊆ F.erase ∅ ∧ (∀ A∈B, 9≤A.card) ∧ B.card = U.card + 1 ∧
      crownRankSum B = U.card^2 := by
  let U := activeGround F
  have hU : 10≤U.card := hn
  have hB : ordinaryCrown U ⊆ F := root_ordinary_crown_subset R hs
  have h9 : ∀ A∈ordinaryCrown U, 9≤A.card := by
    intro A hA
    rcases Finset.mem_insert.mp hA with he|hs
    · rw [he]; omega
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hs
      have h := Finset.card_erase_add_one hx
      omega
  refine ⟨?_,h9,ordinary_crown_card U,?_⟩
  · intro A hA
    refine Finset.mem_erase.mpr ⟨?_,hB hA⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  · change crownRankSum (ordinaryCrown U) = U.card^2
    rw [crown_incidence_identity (U:=U) (fun _ ht => crown_member_ground (hB ht))]
    calc
      _ = ∑ _x ∈ U, U.card := Finset.sum_congr rfl (fun _ hx => ordinary_crown_freq hx)
      _ = U.card^2 := by simp [pow_two]

theorem root_quad_cut_v49 (R : Root F)
    (B : Family α) (hb : B ⊆ F.erase ∅) (h9 : ∀ A∈B, 9≤A.card) :
    let G := (F.erase ∅) \ B
    let b := (G.filter (fun A => A.card=4)).card
    let E := ∑ A∈G, (A.card-4)
    let N := (G.filter (fun A => 5 ≤ A.card)).card
    b^2 ≤ 47*E + b ∧
    b^2 + 50*N ≤ 70*E + b := by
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
  have hB : (∑ A∈B,(f A).card) = 0 := by
    apply Finset.sum_eq_zero
    intro A hA
    have hlo := h9 A hA
    have h : (f A).card ≤ quadCapV49 A.card := quad_block_bound_v49 G A
    unfold quadCapV49 at h
    split_ifs at h <;> omega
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
  change (quadRowsV49 G).card^2 ≤ 47*(∑ A∈G, (A.card-4)) + (quadRowsV49 G).card ∧
    (quadRowsV49 G).card^2 + 50*(G.filter (fun A => 5 ≤ A.card)).card ≤
      70*(∑ A∈G, (A.card-4)) + (quadRowsV49 G).card
  omega

theorem root_quad_large_v49 (R : Root F) (hn : 10≤(activeGround F).card)
    (hs : R.k ≤ R.h+4) :
    let G := (F.erase ∅) \ ordinaryCrown (activeGround F)
    let b := (G.filter (fun A => A.card=4)).card
    let E := ∑ A∈G, (A.card-4)
    let N := (G.filter (fun A => 5 ≤ A.card)).card
    b^2 ≤ 47*E + b ∧
    b^2 + 50*N ≤ 70*E + b := by
  obtain ⟨hb,h9,_,_⟩ := ordinary_cut_large_v49 R hn hs
  exact root_quad_cut_v49 R _ hb h9

#print axioms ordinary_cut_large_v49
#print axioms root_quad_large_v49
end Frankl78
