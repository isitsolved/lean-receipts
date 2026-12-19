import Frankl78.NineArithmeticV49
import Frankl78.TripleTenV49
import Frankl78.FiftyV48

namespace Frankl78
set_option maxHeartbeats 2000000
variable {α : Type*} [DecidableEq α] {F : Family α}

def highFeeV49 (A : Finset α) := if 4 ≤ A.card ∧ A.card ≤ 6 then 10 else 0

/-- Separate the high members B from the remaining triples and four-sets.
Only rank 4 to 6 members of B can absorb the union of two triples. -/
theorem cut_triple_v49 (R : Root F) (B : Family α) (hb : B ⊆ F.erase ∅) :
    let G := (F.erase ∅) \ B
    let a := (crownTriplesV22 G).card
    let b := (G.filter (fun A => A.card=4)).card
    let E := ∑ A∈G, (A.card-4)
    let N := (G.filter (fun A => 5 ≤ A.card)).card
    a+b+N+B.card = 2*R.k ∧ E+4*(a+b+N)+crownRankSum B=crownRankSum F+a ∧
    N≤E ∧ a^2 ≤ a+2*b+10*N+∑ A∈B,highFeeV49 A := by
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
  change a+b+N+B.card = 2*R.k ∧ E+4*(a+b+N)+crownRankSum B=crownRankSum F+a ∧
    N≤E ∧ a^2 ≤ a+2*b+10*N+∑ A∈B,highFeeV49 A
  refine ⟨by omega,by omega,hN,?_⟩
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
      have hR := R.minimal.1.1 p.1 (subF ha) p.2 (subF hd)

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
  have hcap : (∑ A∈G,(f A).card) ≤ 2*b+10*N := by
    have hs : (∑ A∈G,(f A).card) ≤
        ∑ A∈G, ((if A.card=4 then 2 else 0)+(if 5≤A.card then 10 else 0)) := by
      apply Finset.sum_le_sum
      intro A _
      have h : (f A).card ≤ _ := triple_union_bound_ten_v49 hfc A
      split_ifs at h ⊢ <;> omega
    rw [Finset.sum_add_distrib,←Finset.sum_filter,←Finset.sum_filter] at hs
    simpa only [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,Nat.mul_comm] using hs
  have hcost : (∑ A∈B,(f A).card) ≤ ∑ A∈B,highFeeV49 A := by
    apply Finset.sum_le_sum
    intro A _
    have h : (f A).card ≤ _ := triple_union_bound_ten_v49 hfc A
    have he : (f A).card ≤ _ := crown_triple_block_exact_v27 G A
    unfold tailPairCapV27 at he
    unfold highFeeV49
    split_ifs at h he ⊢ <;> omega
  have hsplit : (∑ A∈G,(f A).card) + (∑ A∈B,(f A).card) = ∑ A∈S,(f A).card :=
    Finset.sum_sdiff hb
  have hp : (crownOrderedPairsV22 G).card + a = a^2 := crown_ordered_pair_count_v22 G
  omega

theorem root_ge_ten_v49 (R : Root F) : 10≤(activeGround F).card := by
  by_contra! h
  have hn : (activeGround F).card=9 := by have := root_ge_nine_v48 R; omega
  obtain ⟨m,B,hm,hb,h8,hc,hr,h3,_⟩ := nine_budget_v49 R hn
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hzero : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A hA
    have := h8 A hA
    unfold highFeeV49
    split <;> omega
  rw [hzero,add_zero] at ht
  obtain ⟨hq,hq'⟩ := root_quad_cost_v49 R hn B hb h8 hc hr
  exact nine_final_v49 R.k m (crownTriplesV22 ((F.erase ∅) \ B)).card _ _ _ (root_k_ge_25_v48 R) R.kBound hm
    (by omega) (by omega) hle (by omega) hq hq'

theorem target78_on_nine_v49 [Fintype α] (hn : Fintype.card α ≤ 9) : Target78 α := by
  apply target78_iff_no_root.mpr
  intro G R
  have h := root_ge_ten_v49 R
  have h' := Finset.card_le_univ (activeGround G)
  omega

theorem frankl78_at_most_nine_v49 (hU : UC F) (hN : HasNonemptyMember F)
    (h78 : F.card ≤ 78) (hn : (activeGround F).card ≤ 9) : HalfPoint F :=
  half_on_support_v48 hU hN h78 (target78_on_nine_v49 (by simpa using hn))

#print axioms cut_triple_v49
#print axioms root_ge_ten_v49
#print axioms frankl78_at_most_nine_v49
end Frankl78
