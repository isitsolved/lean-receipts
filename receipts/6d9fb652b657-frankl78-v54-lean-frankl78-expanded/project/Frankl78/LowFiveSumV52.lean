import Frankl78.LowFiveFibreV52
namespace Frankl78.Low52
variable {α : Type*} [DecidableEq α] {F : Family α} {V : Finset α}
set_option maxHeartbeats 3000000

theorem five_upper (R : Root F) (hd : V.card=5) (hz : 9≤(block F V).card) :
    2*F.card + 3*(F.image (fun B=>B \ V)).card + 2*(block F V).card ≤ 5*R.k + 11 := by
  let Z := block F V
  have hdZ : V∈Z := block_top R hd hz
  have hdF : V∈F := (Finset.mem_filter.mp hdZ).1
  have h0 : (∅:Finset α)∈Z := Finset.mem_filter.mpr ⟨R.emptyMember,Finset.empty_subset _⟩
  let proj := fun A : Finset α => A \ V
  let trace := fun A : Finset α => A ∩ V
  let I := F.image proj
  have hproj : ∀ A ∈ F, proj A ∈ I := fun A ha => Finset.mem_image_of_mem _ ha
  have hf : ∀ O ∈ I, (∑ _A ∈ F.filter (fun A => proj A = O), (2 : ℕ)) + 3 + (if (∅ : Finset α)=O then 2*Z.card-11 else 0) ≤
      ∑ A ∈ F.filter (fun A => proj A = O), (trace A).card := by
    intro O hO
    let J := F.filter (fun A => proj A = O)
    by_cases he : (∅ : Finset α)=O
    · subst O
      rw [if_pos rfl]
      have hJ : J=Z := by
        ext T
        simp [J,proj,Z,block,Finset.sdiff_eq_empty_iff_subset]
      change (∑ _A∈J,(2:ℕ))+3+(2*Z.card-11) ≤ ∑ A∈J,(A∩V).card
      rw [hJ,Finset.sum_const,nsmul_eq_mul,Nat.cast_id]
      have hh := block_rank R hd hz
      unfold Z
      omega
    rw [if_neg he, Nat.add_zero]
    let K := J.image trace
    have hi : Set.InjOn trace (↑J : Set (Finset α)) := by
      intro A ha B hb he
      have h : A \ V = B \ V :=
        (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      calc
        A = (A \ V) ∪ trace A := (Finset.sdiff_union_inter _ _).symm
        _ = (B \ V) ∪ trace B := by rw [h,he]
        _ = B := Finset.sdiff_union_inter _ _
    have hu : UC K := by
      intro X hx Y hy
      obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨B,hb,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hfa,hoa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hfb,hob⟩ := Finset.mem_filter.mp hb
      refine Finset.mem_image.mpr ⟨A ∪ B,Finset.mem_filter.mpr
        ⟨R.minimal.1.1 A hfa B hfb,?_⟩,Finset.union_inter_distrib_right _ _ _⟩
      unfold proj at hoa hob ⊢
      rw [Finset.union_sdiff_distrib,hoa,hob,Finset.union_idempotent]
    have hs : ∀ X ∈ K, X ⊆ V := by
      intro X hx
      obtain ⟨A,_,rfl⟩ := Finset.mem_image.mp hx
      exact Finset.inter_subset_right
    have hjoin : ∀ A ∈ J, ∀ X ∈ F, X ⊆ V → trace A ∪ X ∈ K := by
      intro A ha X hx hxd
      obtain ⟨hfa,hoa⟩ := Finset.mem_filter.mp ha
      refine Finset.mem_image.mpr ⟨A ∪ X, Finset.mem_filter.mpr
        ⟨R.minimal.1.1 A hfa X hx,?_⟩,?_⟩
      · unfold proj at hoa ⊢
        rw [Finset.union_sdiff_distrib,hoa,Finset.sdiff_eq_empty_iff_subset.mpr hxd]
        simp
      · unfold trace
        rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr hxd]
    have top : V ∈ K := by
      obtain ⟨A,hf,he⟩ := Finset.mem_image.mp hO
      have h := hjoin A (Finset.mem_filter.mpr ⟨hf,he⟩) V hdF (Finset.Subset.refl _)
      rwa [Finset.union_eq_right.mpr (show trace A ⊆ V from Finset.inter_subset_right)] at h
    have hh := absorb_five hd hz h0 hdZ (fun _ h=>(Finset.mem_filter.mp h).2)
      (fun _ h=>root_nonempty_rank_three R (Finset.mem_filter.mp h).1) hs top (by
        intro T ht B hb
        obtain ⟨A,ha,rfl⟩ := Finset.mem_image.mp ht
        obtain ⟨hf,hv⟩ := Finset.mem_filter.mp hb
        rw [Finset.union_comm]
        exact hjoin A ha B hf hv)
    unfold K at hh
    rw [Finset.card_image_of_injOn hi, Finset.sum_image hi] at hh
    change (∑ _A ∈ J, (2 : ℕ)) + 3 ≤ ∑ A ∈ J, (trace A).card
    rw [Finset.sum_const_nat (m := 2) (fun _ _ => rfl),Nat.mul_comm]
    exact hh
  have hem : (∅ : Finset α)∈I := Finset.mem_image.mpr ⟨∅,R.emptyMember,by simp [proj]⟩
  have hall := Finset.sum_le_sum hf
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_fiberwise_of_maps_to hproj,
    Finset.sum_fiberwise_of_maps_to hproj,Finset.sum_const_nat (m := 2) (fun _ _ => rfl),
    Finset.sum_const_nat (m:=3) (fun _ _=>rfl),Finset.sum_ite_eq,if_pos hem] at hall
  have hcap : (∑ A∈F,(trace A).card)≤V.card*R.k := Low51.budget_sum (J:=V) (fun _ _=>root_cap R _)
  rw [hd] at hcap
  change 2*F.card +3*I.card +2*Z.card ≤ 5*R.k + 11
  change 9≤Z.card at hz
  omega
end Frankl78.Low52
