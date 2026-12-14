import Frankl78.TenCapV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3200000
theorem tail_quad_square_v51 {G : Family α} (hu : UC G) {M : Finset α}
    (hm : M∈G) (h9 : M.card=10) :
    let b := (G.filter (fun X=>X.card=4)).card
    b^2+370≤b+20*(G.filter (fun X=>5≤X.card)).card+70*(∑ X∈G,(X.card-5)) := by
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
  have hq : (∑ A∈G, ((f A).card+(if M=A then 370 else 0))) ≤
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
  change (quadRowsV49 G).card^2+370≤(quadRowsV49 G).card+_+_
  omega

theorem ten_zero (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z ⊆ F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (h9 : M.card=10) (hl : 33≤Z.card) : 4*Z.card ≤ crownRankSum Z+1 := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ h=>root_nonempty_rank_three R (hz h)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := tail_quad_square_v51 hu hm h9
  have hD : 5≤∑ A∈Z,(A.card-5) := by
    have h := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
    dsimp only at h
    omega
  have ha := integer_tangent_v49 (crownTriplesV22 Z).card 10
  have ha' := integer_tangent_v49 (crownTriplesV22 Z).card 11
  have hb := integer_tangent_v49 (Z.filter (fun A=>A.card=4)).card 13
  have hb' := integer_tangent_v49 (Z.filter (fun A=>A.card=4)).card 15
  omega

end Frankl78.D10V53
