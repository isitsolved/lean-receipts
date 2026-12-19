import Frankl78.EightZeroV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4500000

theorem seven_quad_square_v54 {G : Family α} (hu : UC G) {M : Finset α}
    (hm : M∈G) (h9 : M.card=7) :
    let b := (G.filter (fun X=>X.card=4)).card
    b^2+20≤b+20*(G.filter (fun X=>5≤X.card)).card+70*(∑ X∈G,(X.card-5)) := by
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
  have hq : (∑ A∈G, ((f A).card+(if M=A then 20 else 0))) ≤
      ∑ A∈G,(20*(if 5≤A.card then 1 else 0)+70*(A.card-5)) := by
    apply Finset.sum_le_sum
    intro A _
    have hh : (f A).card≤quadCapV49 A.card := quad_block_bound_v49 G A
    unfold quadCapV49 at hh
    by_cases he : M=A
    · subst A
      norm_num [h9] at hh ⊢
      omega
    rw [if_neg he]
    split_ifs at hh ⊢ <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hm,←hblocks,
      Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,←Finset.mul_sum] at hq
  have := quad_pair_count_v49 G
  change (quadRowsV49 G).card^2+20≤(quadRowsV49 G).card+_+_
  omega

theorem seven_tail_arith_v54 (a b N D : ℕ) (h1 : 19≤a+b+N)
    (ht : a^2+10≤a+2*b+10*N) (hq : b^2+20≤b+20*N+70*D)
    (_hd : 2≤D) : a≤N+D+2 := by
  by_contra! h
  have ha := integer_tangent_v49 a 8
  have ha' := integer_tangent_v49 a 10
  have hb := integer_tangent_v49 b 11
  have hb' := integer_tangent_v49 b 14
  have hb3 := integer_tangent_v49 b 16
  have hb2 := integer_tangent_v49 b 13
  have h : a≤14 := by omega
  interval_cases a <;> norm_num at ht <;> omega

theorem seven_zero_rank_v54 (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z ⊆ F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (h8 : M.card=7) (hl : 20≤Z.card) : 4*Z.card ≤ crownRankSum Z+6 := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ h=>root_nonempty_rank_three R (hz h)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := seven_quad_square_v54 hu hm h8
  have hD : 2≤∑ A∈Z,(A.card-5) := by
    have h := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
    dsimp only at h
    omega
  have h := seven_tail_arith_v54 _ _ _ _ (by omega) ht hq hD
  omega

theorem eight_tail_arith8_v54 (a b N D : ℕ) (h1 : 19≤a+b+N)
    (ht : a^2+10≤a+2*b+10*N) (hq : b^2+160≤b+20*N+70*D)
    (_hd : 3≤D) : a≤N+D+1 := by
  by_contra! h
  have ha := integer_tangent_v49 a 8
  have ha' := integer_tangent_v49 a 10
  have hb := integer_tangent_v49 b 11
  have hb' := integer_tangent_v49 b 14
  have hb3 := integer_tangent_v49 b 16
  have hb2 := integer_tangent_v49 b 13
  have h : a≤14 := by omega
  interval_cases a <;> norm_num at ht <;> omega

theorem eight_zero_rank8_v54 (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z ⊆ F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (h8 : M.card=8) (hl : 20≤Z.card) : 4*Z.card ≤ crownRankSum Z+5 := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ h=>root_nonempty_rank_three R (hz h)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := eight_quad_square_v53 hu hm h8
  have hD : 3≤∑ A∈Z,(A.card-5) := by
    have h := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
    dsimp only at h
    omega
  have h := eight_tail_arith8_v54 _ _ _ _ (by omega) ht hq hD
  omega

#print axioms seven_zero_rank_v54
#print axioms eight_zero_rank8_v54
end Frankl78
