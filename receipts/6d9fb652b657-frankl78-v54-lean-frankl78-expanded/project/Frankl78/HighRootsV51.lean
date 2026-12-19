import Frankl78.HighTangentV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4500000

theorem high_counts_v51 {G : Family α} (h0 : (∅:Finset α)∈G)
    (hmin : ∀ A∈G,A≠∅ → 3≤A.card) :
    let a := (crownTriplesV22 G).card
    let b := (G.filter (fun A=>A.card=4)).card
    let c := (G.filter (fun A=>A.card=5)).card
    let N := (G.filter (fun A=>5≤A.card)).card
    let D := ∑ A∈G,(A.card-5)
    a+b+N+1=G.card ∧ (pentSmallV51 G).card=a+b ∧
    3*a+4*b+5*N+D=crownRankSum G ∧ c≤N ∧ N≤D+c ∧
    (∑ A∈G,(A.card-6))=D+c-N := by
  have h1 : (∑ A∈G,((if A.card=3 then 1 else 0)+(if A.card=4 then 1 else 0)+
      (if 5≤A.card then 1 else 0)+(if (∅:Finset α)=A then 1 else 0))) = ∑ _A∈G,(1:ℕ) := by
    apply Finset.sum_congr rfl
    intro A ha
    by_cases he : (∅:Finset α)=A
    · simp [←he]
    have := hmin A ha (Ne.symm he)
    split_ifs <;> omega
  have h2 : (∑ A∈G,(if A.card=3 ∨ A.card=4 then 1 else 0 : ℕ)) =
      ∑ A∈G,((if A.card=3 then 1 else 0)+(if A.card=4 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro A _
    split_ifs <;> omega
  have h3 : (∑ A∈G,(3*(if A.card=3 then 1 else 0)+4*(if A.card=4 then 1 else 0)+
      5*(if 5≤A.card then 1 else 0)+(A.card-5))) = ∑ A∈G,A.card := by
    apply Finset.sum_congr rfl
    intro A ha
    by_cases he : A=∅
    · simp [he]
    have := hmin A ha he
    split_ifs <;> omega
  have h4 : (∑ A∈G,((A.card-6)+(if 5≤A.card then 1 else 0))) =
      ∑ A∈G,((A.card-5)+(if A.card=5 then 1 else 0)) := by
    apply Finset.sum_congr rfl
    intro A _
    split_ifs <;> omega
  have h5 : G.filter (fun A=>A.card=5) ⊆ G.filter (fun A=>5≤A.card) :=
    fun _ h=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.ge⟩
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos h0,←Finset.mul_sum,Finset.sum_boole,
    Nat.cast_id,Finset.sum_const,nsmul_eq_mul,mul_one] at h1 h2 h3 h4
  exact ⟨h1,h2,h3,Finset.card_le_card h5,by omega,by omega⟩

theorem root_high_ordinary_71_v51 (R : Root F) (hspan : R.k≤R.h+4)
    (hn : (activeGround F).card=13 ∨ (activeGround F).card=14)
    (hk : 34≤R.k) (hk' : R.k≤35) : False := by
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
  have hs0 : 68≤C.card+W.card+N+n+1 := by unfold C W N; omega
  have hs1 : C.card+W.card+N≤56 := by unfold C W N; unfold n at hsize; omega
  have hi : crownRankSum G ≤ n*(R.k-n) := by
    rw [crown_incidence_identity (U:=activeGround F) (fun _ ha=>crown_member_ground (hg ha))]
    have h : (∑ x∈activeGround F, freq G x) ≤ ∑ _x∈activeGround F,(R.k-n) := by
      apply Finset.sum_le_sum
      intro x hx
      exact Nat.le_sub_of_add_le ((ordinary_residual_freq R hspan hx).le.trans (root_cap R x))
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact h
  have hd : D≤2*C.card+W.card+(if n=13 then 6 else 19) := by
    unfold C W D
    unfold n at *
    rcases hn with hn|hn <;> rw [hn] at hsize hi ⊢ <;> norm_num <;> omega
  have hC : C ⊆ crownTriplesV22 F := by
    intro T ht
    obtain ⟨ha,h3⟩ := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨hg ha,h3⟩
  have hpay : (n-8)*8 ≤ max 10 (C.card+3)*(n-9) := by
    unfold n
    rcases hn with hn|hn <;> rw [hn] <;> norm_num <;> omega
  have hh := charge_sum_v50 R hC hg (n:=n) rfl (by unfold n;omega) (le_max_right 10 _) hpay
    (fun _ ht=>charge_row_v50 R hspan (Finset.mem_filter.mp (hC ht)).1 (Finset.mem_filter.mp (hC ht)).2)
  have ht : (if n=13 then 150 else 210)*C.card ≤ max 10 (C.card+3)*D := by
    apply le_trans _ hh
    unfold n
    have hv := Nat.mul_le_mul_left C.card (show 5*(activeGround F).card-35≤5*(activeGround F).card-R.k by omega)
    rcases hn with hn|hn <;> rw [hn] at hv ⊢ <;> norm_num at hv ⊢ <;> omega
  have hw : ∀ T∈W,T∈F ∧ T.card=4 := fun _ h=>⟨hg (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have hp : ∀ T∈P,T∈F ∧ T.card=5 := fun _ h=>⟨hg (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  obtain ⟨ha,hb⟩ := high_quad_scalar_v51 n C.card W.card D N hn hs1 hd ht
    (high_quad_tan_v51 R hspan hn hk hk' hw (by omega))
  apply high_pent_scalar_v51 n C.card W.card P.card D N hn hs0 hs1 hd hc hc' ha hb
  intro i
  have hu := high_pent_tan_v51 R hspan hn hk hk' hp (by unfold P; unfold N at hs1;omega) i
  dsimp only at hu
  unfold G at hD he
  rw [he,hD] at hu
  exact hu

#print axioms root_high_ordinary_71_v51
end Frankl78
