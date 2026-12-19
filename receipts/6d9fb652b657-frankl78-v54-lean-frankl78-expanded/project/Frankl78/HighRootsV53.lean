import Frankl78.HighTail14V53
import Frankl78.HighTail15V53
import Frankl78.HighTail16V53
import Frankl78.HighCoverV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4500000
theorem root_high_ordinary_v53 (R : Root F) (hspan : R.k≤R.h+4)
    (hn : (activeGround F).card=14 ∨ (activeGround F).card=15 ∨ (activeGround F).card=16)
    (hk : 37≤R.k) : False := by
  have hk' := R.kBound
  let G := ordinaryResidual F
  let C := crownTriplesV22 G
  let W := G.filter (fun A=>A.card=4)
  let P := G.filter (fun A=>A.card=5)
  let N := (G.filter (fun A=>5≤A.card)).card
  let D := ∑ A∈G,(A.card-5)
  let n := (activeGround F).card
  have hg : G⊆F := Finset.sdiff_subset
  have h0 : (∅:Finset α)∈G := by
    refine Finset.mem_sdiff.mpr ⟨R.emptyMember,?_⟩
    intro h
    have := ordinary_member_min_v51 h
    rw [Finset.card_empty] at this
    omega
  obtain ⟨hs,he,hI,hc,hc',hD⟩ := high_counts_v51 h0 (fun A h=>root_nonempty_rank_three R (hg h))
  have hsize : G.card+n=2*R.k := by
    have := R.size
    have := ordinary_residual_count R hspan
    unfold G n
    omega
  have hs0 : C.card+W.card+N+n+1=2*R.k := by unfold C W N; omega
  have hs1 : C.card+W.card+N≤61 := by unfold C W N; unfold n at hsize; omega
  have hi : crownRankSum G ≤ n*(R.k-n) := by
    rw [crown_incidence_identity (U:=activeGround F) (fun _ ha=>crown_member_ground (hg ha))]
    have h : (∑ x∈activeGround F, freq G x) ≤ ∑ _x∈activeGround F,(R.k-n) := by
      apply Finset.sum_le_sum
      intro x hx
      exact Nat.le_sub_of_add_le ((ordinary_residual_freq R hspan hx).le.trans (root_cap R x))
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact h
  have hd : D≤2*C.card+W.card+(if n=14 then 31 else if n=15 then 45 else 57) := by
    unfold C W D
    unfold n at *
    rcases hn with hn|hn|hn <;> rw [hn] at hsize hi ⊢ <;> norm_num <;> omega
  have hC : C ⊆ crownTriplesV22 F := by
    intro T ht
    obtain ⟨ha,h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hg ha,h3⟩
  have hpay : (n-8)*8 ≤ max 10 (C.card+3)*(n-9) := by
    unfold n
    rcases hn with hn|hn|hn <;> rw [hn] <;> norm_num <;> omega
  have hh := charge_sum_v50 R hC hg (n:=n) rfl (by unfold n;omega) (le_max_right 10 _) hpay
    (fun _ ht=>charge_row_v50 R hspan (Finset.mem_filter.mp (hC ht)).1 (Finset.mem_filter.mp (hC ht)).2)
  have ht : ((n-8)*(5*n-38))*C.card ≤ max 10 (C.card+3)*D := by
    apply le_trans _ hh
    unfold n
    have hv := Nat.mul_le_mul_left C.card (show 5*(activeGround F).card-38≤5*(activeGround F).card-R.k by omega)
    rcases hn with hn|hn|hn <;> rw [hn] at hv ⊢ <;> norm_num at hv ⊢ <;> omega
  have hw : ∀ T∈W,T∈F ∧ T.card=4 := fun _ h=>⟨hg (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have hp : ∀ T∈P,T∈F ∧ T.card=5 := fun _ h=>⟨hg (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩

  let E := ∑ A∈G,(A.card-6)
  have he0 : (n-7)*E≤(n-8)*D := high_excess_v53 (by omega)
  have hpt : 2≤C.card → 2*(5*n-38)≤E+4 := by
    intro h
    have h1 := pair_high_v53 R hspan (by omega) h
    dsimp only at h1
    unfold E G n
    omega
  obtain ⟨Q,hq,hq',hj⟩ := high_quad_tan_v53 R hspan hn hk hk' hw (by omega)
  have hp' : ∀ i : ℕ, (n-11)*((16*n+10*(2*i+1))*P.card) ≤
        (n-11)*((269+4*(C.card+W.card))*P.card+2*n*(i*(i+1))) + max 81 (4*P.card+5)*E := by
    intro i
    have hu := high_pent_tan_v53 R hspan hn hk hk' hp (by unfold P; unfold N at hs1;omega) i
    dsimp only at hu
    unfold G at he
    rw [he] at hu
    exact hu
  have hp0 := quadratic_pent_v53 n C.card W.card P.card E (by unfold n;omega) hp'
  obtain ⟨ha,hb⟩ := high_coarse_v53 n C.card W.card D E Q hn (by omega) hd he0 ht hpt hq hq'
  have ht16 : n=16 → C.card=0 → W.card=0 → 10≤E ∨ 12≤P.card := by
    intro h hC hW
    have hN : 57≤N := by omega
    exact high_six_forced_v53 R hspan hk h hN
  have hle : E+(if n=14 then 30 else if n=15 then 15 else 2)≤P.card+3*C.card+2*W.card := by
    have hD' : E=D+P.card-N := hD
    unfold C W N at hs0
    unfold N P at hD'
    unfold C W P
    unfold n C W D at *
    rcases hn with h|h|h <;> rw [h] at hsize hi ⊢ <;> norm_num <;> omega
  have hle' := he0.trans (Nat.mul_le_mul_left _ hd)
  have hx : n=14 ∨ n=15 ∨ n=16 := hn
  change ∀ i : ℕ, (12*n+8*(2*i+1))*W.card≤(156+5*C.card)*W.card+2*n*(i*(i+1))+Q at hq
  change (n-10)*Q≤max (if n=16 then min 54 (10*W.card) else 54) (3*W.card+5)*E at hq'
  change 1≤C.card → (n-10)*(5*n-38)≤4*E ∧
          ((3*W.card+5)*(n-11)≤40*(n-10) → 4*(n-11)*Q+
             (40*(n-10)-(3*W.card+5)*(n-11))*(5*n-38)≤160*E) at hj
  generalize C.card = a at ha ht16 hle hle' hq hq' hj hp0
  generalize n = m at hx ht16 hle hle' hq hq' hj hp0
  rcases hx with rfl|rfl|rfl <;> interval_cases a
  · exact high_tail_14_0_v53 _ _ _ _ hb hle hle' hq hq' hj ht16 hp0
  · exact high_tail_14_1_v53 _ _ _ _ hb hle hle' hq hq' hj ht16 hp0
  · exact high_tail_15_0_v53 _ _ _ _ hb hle hle' hq hq' hj ht16 hp0
  · exact high_tail_15_1_v53 _ _ _ _ hb hle hle' hq hq' hj ht16 hp0
  · exact high_tail_16_0_v53 _ _ _ _ hb hle hle' hq hq' hj ht16 hp0
  · exact high_tail_16_1_v53 _ _ _ _ hb hle hle' hq hq' hj ht16 hp0

#print axioms root_high_ordinary_v53
end Frankl78
