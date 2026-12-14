import Frankl78.UpperCapV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem sink_cap_v51 (R : Root F) (hk : R.k=35)
    {H G : Family α} {W : Finset α} {Q : α → Finset α}
    (hH : H⊆F) (hu : UC H) (ha : Absorbs F H)
    (hW : W⊆activeGround F) (h8 : W.card=8)
    (hi : Set.InjOn (fun A=>A∩W) (↑H : Set (Finset α)))
    (hQ : ∀ w∈W,Threshold H w (Q w)) (hij : Set.InjOn Q (↑W : Set α))
    (ht : activeGround F ∈ H) (hnt : activeGround F ∉ W.image Q)
    (hg : G⊆F) (hgm : ∀ B∈G,B⊆W) (hg36 : G.card=36) (hh : H.card≤23) :
    (∑ A∈F \ H,(A∩W).card)+2*(H.card-9) ≤ 217 := by
  let B := insert (activeGround F) (W.image Q)
  let K := H \ B
  let f := fun A:Finset α=>A∩W
  have hb : B⊆H := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|h
    · exact ht
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    exact (hQ _ hx).1
  have h9 : B.card=9 := by
    unfold B
    rw [Finset.card_insert_of_not_mem hnt,Finset.card_image_of_injOn hij,h8]
  have hK : K⊆H := Finset.sdiff_subset
  have hkc : K.card+B.card=H.card := Finset.card_sdiff_add_card_eq_card hb
  have hKt : activeGround F∉K := fun h=>(Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  have hKs : ∀ w∈W,Q w∉K := fun w hw h=>(Finset.mem_sdiff.mp h).2
    (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hw))
  have hcol : ∀ w∈W,freq (F \ H) w+freq H w≤R.k := fun w _=>
    (freq_sdiff_exact_v8 hH w).le.trans (root_cap R w)
  have hbud : ∀ w∈W,freq (F \ H) w+freq K w+W.card≤R.k :=
    fun _ hw=>basic_upper_frequency_budget
      (fun _ hm=>ha _ (Finset.mem_sdiff.mp hm).1) hK hQ hij ht (fun _ hy=>hW hy) hKt hKs hcol hw
  have hsum := Finset.sum_le_sum hbud
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.sum_const,
    nsmul_eq_mul,nsmul_eq_mul,Nat.cast_id,←trace_incidence_v50,←trace_incidence_v50,h8,hk] at hsum
  have hHi : UC (H.image f) := by
    intro A hA X hX
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hX
    exact Finset.mem_image.mpr ⟨_,hu _ hU _ hV,Finset.union_inter_distrib_right _ _ _⟩
  have hsub : ∀ A∈H.image f,A⊆W := by
    intro A hA
    obtain ⟨U,_,rfl⟩ := Finset.mem_image.mp hA
    exact Finset.inter_subset_right
  have hAbs : Absorbs G (H.image f) := by
    intro A hA X hX
    obtain ⟨V,hV,rfl⟩ := Finset.mem_image.mp hX
    refine Finset.mem_image.mpr ⟨_,ha _ (hg hA) _ hV,?_⟩
    unfold f
    rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr (hgm _ hA)]
  have hki : Set.InjOn f (↑K : Set (Finset α)) := hi.mono hK
  have hkc' : (K.image f).card=K.card := Finset.card_image_of_injOn hki
  have hhc' : (H.image f).card=H.card := Finset.card_image_of_injOn hi
  have hr := unused_rank_v51 hHi hsub (Finset.image_subset_image hK) (by omega) (by omega) hgm
    (fun _ h=>root_nonempty_rank_three R (hg h)) (by omega) (by omega) hAbs
  unfold crownRankSum at hr
  rw [Finset.sum_image hki] at hr
  unfold f at hr hkc'
  omega
#print axioms sink_cap_v51
end Frankl78
