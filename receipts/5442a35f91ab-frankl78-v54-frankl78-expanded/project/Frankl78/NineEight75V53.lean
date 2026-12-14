import Frankl78.EightZeroV51
namespace Frankl78.Nine51
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

theorem z8_arith75 (a b N D : ℕ) (h1 : 28≤a+b+N)
    (ht : a^2+10≤a+2*b+10*N) (hq : b^2+160≤b+20*N+70*D)
    (hd : 3≤D) : a≤N+D ∧ (37≤a+b+N → a+2≤N+D) := by
  have ha := integer_tangent_v49 a 10
  have ha' := integer_tangent_v49 a 8
  have ha2 := integer_tangent_v49 a 12
  have hb := integer_tangent_v49 b 14
  have hb' := integer_tangent_v49 b 17
  have hb'' := integer_tangent_v49 b 11
  have hb2 := integer_tangent_v49 b 15
  have hb3 := integer_tangent_v49 b 20
  by_contra! h
  have h : a≤16 := by omega
  interval_cases a <;> norm_num at ht <;> omega

theorem z8_75 (R : Root F) {Z : Family α} {M : Finset α}
    (hz : Z ⊆ F) (hu : UC Z) (h0 : ∅∈Z) (hm : M∈Z)
    (h8 : M.card=8) (hl : 29≤Z.card) :
    4*Z.card ≤ crownRankSum Z + (if 38≤Z.card then 2 else 4) := by
  have hr : ∀ A∈Z,A≠∅ → 3≤A.card := fun _ h=>root_nonempty_rank_three R (hz h)
  obtain ⟨hs,_,hi,_,_,_⟩ := high_counts_v51 h0 hr
  have ht := Rank50.tail_pair R hz hu hm (by omega)
  have hq := eight_quad_square_v51 hu hm h8
  have hD : 3≤∑ A∈Z,(A.card-5) := by
    have h := Finset.single_le_sum (f:=fun A : Finset α=>A.card-5) (fun _ _=>Nat.zero_le _) hm
    dsimp only at h
    omega
  have := z8_arith75 _ _ _ _ (by omega) ht hq hD
  split <;> omega
#print axioms z8_75
end Frankl78.Nine51
