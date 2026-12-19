import Frankl78.SingletonBudgetV50

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2200000
/-- A union-closed subfamily on at most seven coordinates with no singleton
or pair and at most two triples in each four-set cannot have 25 members
while all its frequencies remain at most thirteen. -/
theorem seven_small_column_v50 (R : Root F)
    (Z : Family α) (hz : Z ⊆ F) (hu : UC Z) (h0 : (∅ : Finset α)∈Z)
    (hn : (activeGround Z).card ≤ 7) (hcap : ∀ x∈activeGround Z, freq Z x ≤ 13) :
    Z.card ≤ 24 := by
  let G := Z.erase (∅ : Finset α)
  let S := G
  have subF : G ⊆ F := Finset.Subset.trans (Finset.erase_subset _ _) hz
  have small : ∀ T ∈ G, 3 ≤ T.card := by
    intro T hT
    obtain ⟨hne,hzT⟩ := Finset.mem_erase.mp hT
    exact root_nonempty_rank_three R (hz hzT) hne
  have hc : G.card + 1 = Z.card := Finset.card_erase_add_one h0
  have hi : crownRankSum G ≤ (activeGround Z).card * 13 := by
    rw [crown_incidence_identity (U:=activeGround Z) (fun _ hT => crown_member_ground (Finset.mem_erase.mp hT).2)]
    have h := Finset.sum_le_sum (s:=activeGround Z) (fun x hx =>
      (freq_mono (show G ⊆ Z from Finset.erase_subset _ _) x).trans (hcap x hx))
    simpa using h
  let a := (crownTriplesV22 G).card
  let b := (G.filter (fun A => A.card=4)).card
  let E := ∑ A∈G, (A.card-4)
  let N := (G.filter (fun A => 5 ≤ A.card)).card
  have hg : a+b+N=G.card := by
    have eqs : (∑ A∈G, ((if A.card=3 then 1 else 0 : ℕ) +
        (if A.card=4 then 1 else 0) + (if 5≤A.card then 1 else 0))) =
        ∑ _A∈G, (1:ℕ) := by
      apply Finset.sum_congr rfl
      intro A hA
      have := small A hA
      split_ifs <;> omega
    simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,
      Nat.cast_id,mul_one] at eqs
    exact eqs
  have hE : E+4*G.card=crownRankSum G+a := by
    have eqs : (∑ A∈G,(A.card-4 + 4)) =
        ∑ A∈G, (A.card + (if A.card=3 then 1 else 0)) := by
      apply Finset.sum_congr rfl
      intro A hA
      have := small A hA
      split <;> omega
    simp only [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,
      Nat.cast_id] at eqs
    rw [Nat.mul_comm G.card 4] at eqs
    exact eqs
  have hN : N≤E := by
    have le : (∑ A∈G, (if 5≤A.card then 1 else 0 : ℕ)) ≤ ∑ A∈G,(A.card-4) := by
      apply Finset.sum_le_sum
      intro A _
      split <;> omega
    rw [Finset.sum_boole,Nat.cast_id] at le
    exact le
  have htot : N + 4*G.card + 2 ≤ 91 + a := by
    by_cases he : (activeGround Z).card=7
    · obtain ⟨M,hm,_,hmax⟩ := exists_join_bound hu ∅ h0 Z (fun _ h => h)
      have hem : M = activeGround Z := by
        apply Finset.Subset.antisymm (crown_member_ground hm)
        intro x hx
        obtain ⟨T,hT,hxT⟩ := mem_activeGround.mp hx
        exact hmax T hT hxT
      have h7 : M.card=7 := by rw [hem,he]
      have hmg : M∈G := Finset.mem_erase.mpr ⟨by intro h; rw [h,Finset.card_empty] at h7; omega,hm⟩
      have hh : (∑ A∈G, ((if 5 ≤ A.card then 1 else 0 : ℕ) + (if A=M then 2 else 0))) ≤
          ∑ A∈G, (A.card-4) := by
        apply Finset.sum_le_sum
        intro A _
        by_cases h : A=M
        · subst A; simp [h7]
        · rw [if_neg h]; split <;> omega
      have hsingle : (∑ A∈G, (if A=M then 2 else 0 : ℕ))=2 := by simp [hmg]
      rw [Finset.sum_add_distrib,hsingle,Finset.sum_boole,Nat.cast_id] at hh
      change N+2 ≤ E at hh
      omega
    · omega
  have hfc : ∀ D : Finset α, D.card=4 →
        ((crownTriplesV22 G).filter (fun A => A ⊆ D)).card ≤ 2 := by
    intro D hD
    apply le_trans _ (no_three_in_four_v49 R hD)
    apply Finset.card_le_card
    intro A hA
    obtain ⟨h,hd⟩ := Finset.mem_filter.mp hA
    obtain ⟨hG,h3⟩ := Finset.mem_filter.mp h
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨subF hG,h3⟩,hd⟩
  let f := crownTripleBlockV22 G
  have hfdis : ∀ A∈S,∀ D∈S,A≠D→Disjoint (f A) (f D) := by
    intro A hA D hD hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hpair : S.biUnion f=crownOrderedPairsV22 G := by
    ext p
    constructor
    · intro hp
      obtain ⟨A,hA,hp⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      have hpp := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨ha,h3⟩ := Finset.mem_filter.mp hpp.1
      obtain ⟨hd,hd3⟩ := Finset.mem_filter.mp hpp.2
      have hR := hu p.1 (Finset.mem_erase.mp ha).2 p.2 (Finset.mem_erase.mp hd).2

      have hU : p.1 ∪ p.2 ∈ S := by
        have hlo := Finset.card_le_card (show p.1 ⊆ p.1 ∪ p.2 from Finset.subset_union_left)
        apply Finset.mem_erase.mpr
        refine ⟨?_,hR⟩
        intro he
        rw [he,Finset.card_empty] at hlo
        omega
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hU,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hblocks := crown_disjoint_blocks_v22 S f hfdis
  rw [hpair] at hblocks
  have hpairbound : (crownOrderedPairsV22 G).card ≤ 2*b+10*N := by
    rw [hblocks]
    have hs : (∑ A∈G,(f A).card) ≤
        ∑ A∈G, ((if A.card=4 then 2 else 0)+(if 5≤A.card then 10 else 0)) := by
      apply Finset.sum_le_sum
      intro A _
      have h : (f A).card ≤ _ := triple_union_bound_ten_v49 hfc A
      split_ifs at h ⊢ <;> omega
    rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter] at hs
    simpa [b,N,Nat.mul_comm] using hs
  have hp : (crownOrderedPairsV22 G).card+a=a^2 := crown_ordered_pair_count_v22 G
  by_contra! hh
  have h7 : 7≤a := by omega
  have hm := Nat.mul_le_mul_right a h7
  rw [←pow_two] at hm
  omega

#print axioms seven_small_column_v50
end Frankl78
