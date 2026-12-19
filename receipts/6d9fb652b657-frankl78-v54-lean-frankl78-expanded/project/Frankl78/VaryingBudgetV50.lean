import Frankl78.ThreeHitBridge
import Frankl78.FiftySixV49
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

theorem trace_incidence_v50 (A : Family α) (V : Finset α) :
    (∑ T∈A,(T ∩ V).card) = ∑ x∈V,freq A x := by
  rw [←incidence_sum_v48]
  apply Finset.sum_congr rfl
  intro T _
  unfold traceRankV48
  rw [show V.filter (fun i => i∈T) = T ∩ V by ext; simp [and_comm]]

theorem low_varying_budget_v50 (R : Root F) :
    (∑ A∈lower F R.z, (A ∩ rootVarying F R.z).card) + 2*R.h ≤ R.d*R.k + R.d + 2 := by
  let V := rootVarying F R.z
  let H := upper F R.z
  let K := H.image (fun A=>A∩V)
  have hi : Set.InjOn (fun A=>A∩V) (↑H : Set (Finset α)) :=
    fun _ ha _ hb h=>root_upper_projection_inj ha hb h
  have hc : K.card=R.h := Finset.card_image_of_injOn hi
  have hs : K.filter (fun T=>T.card=1) ⊆ V.powersetCard 1 := by
    intro T ht
    obtain ⟨hm,h1⟩ := Finset.mem_filter.mp ht
    obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,h1⟩
  have h1 := Finset.card_le_card hs
  rw [Finset.card_powersetCard,Nat.choose_one_right] at h1
  have hz : (K.filter (fun T=>T.card=0)).card≤1 := by
    apply Finset.card_le_one.mpr
    intro X hX Y hY
    rw [Finset.card_eq_zero.mp (Finset.mem_filter.mp hX).2,
        Finset.card_eq_zero.mp (Finset.mem_filter.mp hY).2]
  have hb : (∑ _T∈K,(2:ℕ)) ≤
      ∑ T∈K,(T.card + (if T.card=1 then 1 else 0) + 2*(if T.card=0 then 1 else 0)) := by
    apply Finset.sum_le_sum
    intro T _
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,
    Finset.sum_boole,Finset.sum_boole,Nat.cast_id,Nat.cast_id,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,hc] at hb
  have ht : (∑ A∈K,A.card)=∑ i∈V,freq H i := by
    unfold K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 H V
  have hcap := Finset.sum_le_sum (s:=V) (fun _ hx=>root_varying_combined_cap R hx)
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hcap
  rw [trace_incidence_v50]
  change (∑ i∈V,freq (lower F R.z) i)+2*R.h≤V.card*R.k+V.card+2
  dsimp only [H] at *
  omega

#print axioms low_varying_budget_v50
end Frankl78
