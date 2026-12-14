import Frankl78.TenBandV53
namespace Frankl78.D10V53
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3600000

theorem zero_77 (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z⊆F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z) (h10 : M.card=10) (h32 : 32≤Z.card) :
    4*Z.card ≤ crownRankSum Z := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ hb=>root_nonempty_rank_three R (hz hb)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := tail_quad_square_v51 hu hm h10
  have hD := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
  dsimp only at hD hq
  have ha := discrete_square_v51 (crownTriplesV22 Z).card 10
  have ha' := discrete_square_v51 (crownTriplesV22 Z).card 11
  have hb := discrete_square_v51 (Z.filter (fun A=>A.card=4)).card 13
  have hb' := discrete_square_v51 (Z.filter (fun A=>A.card=4)).card 15
  have hb'' := discrete_square_v51 (Z.filter (fun A=>A.card=4)).card 17
  by_contra! h
  have ha9 : 9≤(crownTriplesV22 Z).card := by omega
  have ha13 : (crownTriplesV22 Z).card≤13 := by omega
  interval_cases (crownTriplesV22 Z).card <;> norm_num at ht <;> omega
#print axioms zero_77
end Frankl78.D10V53
