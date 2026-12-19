import Frankl78.TenTangentsV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3200000
theorem variable_quad_v53 {G : Family α} (hu : UC G) {M : Finset α}
    (hm : M∈G) (h6 : 6≤M.card) (h9 : M.card≤10) :
    let b := (G.filter (fun X=>X.card=4)).card
    b^2+(if M.card=10 then 370 else 140*M.card-960)≤b+20*(G.filter (fun X=>5≤X.card)).card+70*(∑ X∈G,(X.card-5)) := by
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
  have hq : (∑ A∈G, ((f A).card+(if M=A then (if M.card=10 then 370 else 140*M.card-960) else 0))) ≤
      ∑ A∈G,(20*(if 5≤A.card then 1 else 0)+70*(A.card-5)) := by
    apply Finset.sum_le_sum
    intro A _
    have hh : (f A).card≤quadCapV49 A.card := quad_block_bound_v49 G A
    unfold quadCapV49 at hh
    by_cases he : M=A
    · subst A
      rw [if_pos rfl]
      split_ifs at hh ⊢ <;> omega
    rw [if_neg he]
    split_ifs at hh ⊢ <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hm,←hblocks,
      Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,←Finset.mul_sum] at hq
  have := quad_pair_count_v49 G
  change (quadRowsV49 G).card^2+(if M.card=10 then 370 else 140*M.card-960)≤(quadRowsV49 G).card+_+_
  omega

theorem finish_zero (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z⊆F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (hmax : ∀ B∈Z,B⊆M) (h6 : 6≤M.card) (h9 : M.card≤10) (h37 : Z.card≤37)
    {p : ℕ} (hp : crownRankSum Z+p+5=5*Z.card)
    (h1 : Z.card+48≤p+7*M.card) :
    let a := (crownTriplesV22 Z).card
    let b := (Z.filter (fun A=>A.card=4)).card
    a≤14 ∧ (M.card≤9 → 50*p≤120*a+630) ∧
    (M.card=10 → 70*p≤120*a+1000 ∧ p+5≤2*a+b) := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ hb=>root_nonempty_rank_three R (hz hb)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  by_cases h : M.card=6
  · have := tail_six_v50 R hz hu h0 hm hmax h
    omega
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := variable_quad_v53 hu hm h6 h9
  have hD := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
  have ha := integer_tangent_v49 (crownTriplesV22 Z).card 14
  have hb := discrete_square_v51 (Z.filter (fun A=>A.card=4)).card 25
  dsimp only at hD hq ⊢
  split_ifs at hq <;> omega

theorem finish_quad (a b p r e c : ℕ) (hp : 13≤p) (hq : 5+c≤p)
    (hlo : 7≤c) (hl : 7*r≤2*c) (he : e+c≤16+p)
    (ht : 70*p≤120*a+1000) (ht' : p+5≤2*a+b)
    (hr : (r=2 ∧ a≤2) ∨ (r=3 ∧ a≤3))
    (hc : 3*(4*b+2*(2*6+1)*4*b) ≤ 3*((12*0+5*a)*b+2*10*(6*(6+1)))+
      max (12*r) (3*b+25)*e) : False := by
  have hb : 14≤b := by omega
  rw [max_eq_right (by omega)] at hc
  have he1 : e≤26 := by omega
  have he2 : e≤24 ∨ a≤2 := by omega
  by_cases h : b≤15
  · interval_cases b <;> norm_num at hc <;> omega
  rcases hr with ⟨hr,ha⟩|⟨hr,ha⟩
  · have h1 := Nat.mul_le_mul_left (3*b+25) he1
    have h2 := Nat.mul_le_mul_right b ha
    nlinarith only [h1,h2,hc,h]
  by_cases hh : a≤2
  · have h1 := Nat.mul_le_mul_left (3*b+25) he1
    have h2 := Nat.mul_le_mul_right b hh
    nlinarith only [h1,h2,hc,h]
  have h1 := Nat.mul_le_mul_left (3*b+25) (he2.resolve_right hh)
  have h2 := Nat.mul_le_mul_right b ha
  nlinarith only [h1,h2,hc,h]
#print axioms finish_zero
#print axioms finish_quad
end Frankl78.D10V53
