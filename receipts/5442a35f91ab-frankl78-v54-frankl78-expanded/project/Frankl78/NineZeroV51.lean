import Frankl78.HighRootsV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4500000

theorem tail_quad_square_v51 {G : Family α} (hu : UC G) {M : Finset α}
    (hm : M∈G) (h9 : M.card=9) :
    let b := (G.filter (fun X=>X.card=4)).card
    b^2+300≤b+20*(G.filter (fun X=>5≤X.card)).card+70*(∑ X∈G,(X.card-5)) := by
  let f := quadBlockV49 G
  have hd : ∀ A∈G,∀ D∈G,A≠D→Disjoint (f A) (f D) := by
    intro A hA D hD hn
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact hn ((Finset.mem_filter.mp hp).2.symm.trans (Finset.mem_filter.mp hq).2)
  have hpair : G.biUnion f=quadPairsV49 G := by
    ext p
    constructor
    · intro hp
      obtain ⟨A,hA,hp⟩ := Finset.mem_biUnion.mp hp
      exact (Finset.mem_filter.mp hp).1
    · intro hp
      have hpp := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨ha,h4⟩ := Finset.mem_filter.mp hpp.1
      obtain ⟨hd,_⟩ := Finset.mem_filter.mp hpp.2
      have hU := hu p.1 ha p.2 hd
      exact Finset.mem_biUnion.mpr ⟨p.1∪p.2,hU,Finset.mem_filter.mpr ⟨hp,rfl⟩⟩
  have hblocks := crown_disjoint_blocks_v22 G f hd
  rw [hpair] at hblocks
  have hq : (∑ A∈G, ((f A).card+(if M=A then 300 else 0))) ≤
      ∑ A∈G,(20*(if 5≤A.card then 1 else 0)+70*(A.card-5)) := by
    apply Finset.sum_le_sum
    intro A _
    have hh : (f A).card≤quadCapV49 A.card := quad_block_bound_v49 G A
    unfold quadCapV49 at hh
    by_cases he : M=A
    · subst A
      norm_num [h9] at hh ⊢
      exact hh
    rw [if_neg he]
    split_ifs at hh ⊢ <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hm,←hblocks,
      Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,←Finset.mul_sum] at hq
  have := quad_pair_count_v49 G
  change (quadRowsV49 G).card^2+300≤(quadRowsV49 G).card+_+_
  omega

theorem nine_tail_arith_v51 (a b N D : ℕ) (h1 : 30≤a+b+N)
    (ht : a^2+10≤a+2*b+10*N) (hq : b^2+300≤b+20*N+70*D)
    (hd : 4≤D) (hl : N+D+2≤a+4) :
    a=10 ∧ b=12 ∧ N=8 ∧ D=4 := by
  have ha := integer_tangent_v49 a 10
  have ha' := integer_tangent_v49 a 11
  have hb := integer_tangent_v49 b 12
  have hb' := integer_tangent_v49 b 15
  have hb3 := integer_tangent_v49 b 14
  have hb2 := integer_tangent_v49 b 17
  have h : a≤14 := by omega
  interval_cases a <;> norm_num at ht <;> omega

theorem nine_zero_rank_v51 (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z ⊆ F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z) (hmx : ∀ B∈Z,B⊆M)
    (h9 : M.card=9) (hl : 31≤Z.card) : 4*Z.card ≤ crownRankSum Z+1 := by
  by_contra! hbad
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ h=>root_nonempty_rank_three R (hz h)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := tail_quad_square_v51 hu hm h9
  have hD : 4≤∑ A∈Z,(A.card-5) := by
    have h := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
    dsimp only at h
    omega
  obtain ⟨ha,hb,hN,hD'⟩ := nine_tail_arith_v51 _ _ _ _ (by omega) ht hq hD (by omega)
  have hsmall : ∀ X∈Z,X≠M → X.card≤5 := by
    intro X hX hx
    have hd := Finset.sum_erase_add Z (fun A:Finset α=>A.card-5) hm
    have hh := Finset.single_le_sum (f:=fun A:Finset α=>A.card-5)
      (fun _ _=>Nat.zero_le _) (Finset.mem_erase.mpr ⟨hx,hX⟩)
    dsimp only at hh hd
    omega
  obtain ⟨X,hX,hY,hXY,hn⟩ := Finset.one_lt_card.mp
    (show 1<(Z.filter (fun A=>5≤A.card)).card by omega)
  obtain ⟨U,huZ,hu5,huM⟩ : ∃ U∈Z,5≤U.card ∧ U≠M := by
    by_cases h : X=M
    · exact ⟨hY,(Finset.mem_filter.mp hXY).1,(Finset.mem_filter.mp hXY).2,by grind⟩
    exact ⟨X,(Finset.mem_filter.mp hX).1,(Finset.mem_filter.mp hX).2,h⟩
  have h5 : U.card=5 := by have := hsmall _ huZ huM; omega
  have hsub : ∀ T∈crownTriplesV22 Z,T⊆U := by
    intro T hT
    obtain ⟨hm,h3⟩ := Finset.mem_filter.mp hT
    have hh := Finset.card_union_le T U
    have hs := hsmall _ (hu T hm U huZ) (by intro he; rw [he] at hh; omega)
    have he := Finset.eq_of_subset_of_card_le (show U⊆T∪U from Finset.subset_union_right) (by omega)
    exact he.symm ▸ (show T⊆T∪U from Finset.subset_union_left)
  have he : (crownTriplesV22 Z).filter (fun T=>T⊆U)=crownTriplesV22 Z :=
    Finset.filter_true_of_mem hsub
  have h := triple_four_incidence_v49 (Rank50.inherited_four R hz) U
  rw [he,h5,ha] at h
  exact (by decide : ¬ (10*2≤10)) h

#print axioms nine_zero_rank_v51
end Frankl78
