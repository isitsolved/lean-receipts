import Frankl78.NineUnused77V54
import Frankl78.NineThreshold75V53
import Frankl78.NineZeroV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem nine_rank_cap_77_v54 (R : Root F) (hk : R.k=38) (hd : R.d=9) (hh : 26≤R.h ∧ R.h≤29)
    {Z : Family α} {M : Finset α} (hz : Z⊆lower F R.z)
    (hM : M⊆rootVarying F R.z) (hv : ∀ B∈Z,B⊆rootVarying F R.z)
    (hr : ∀ B∈Z,B≠∅→3≤B.card) (hl : 28≤Z.card ∧ R.h<Z.card)
    (hfreq : ∀ x∈rootVarying F R.z,freq Z x+5≤Z.card) :
    (∑ B∈lower F R.z,(B∩M).card)+3*(R.h-10) ≤ M.card*29+(9-M.card)*(R.h-10)+7+(R.h+5-Z.card) := by
  obtain ⟨C⟩ := root_upper_data R
  let V := rootVarying F R.z
  let f := fun B : Finset α=> B∩V
  let H := (upper F R.z).image f
  let K := C.K.image f
  have inj : Set.InjOn f (↑(upper F R.z) : Set (Finset α)) :=
    fun _ ha _ hb h=>root_upper_projection_inj ha hb h
  have hi := inj.mono (show (↑C.K : Set (Finset α)) ⊆ ↑(upper F R.z) from C.sub)
  have hc : H.card=R.h := Finset.card_image_of_injOn inj
  have hkc : K.card=C.K.card := Finset.card_image_of_injOn hi
  have hvc : V.card=R.d := rfl
  have hsize := C.size
  have hu : UC H := by
    intro A ha B hb
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hb
    exact Finset.mem_image.mpr ⟨_,upper_UC R.minimal.1.1 _ _ hX _ hY,Finset.union_inter_distrib_right _ _ _⟩
  have hsub : ∀ A∈H,A⊆V := by
    intro A ha
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.inter_subset_right
  have habs := cut_absorbs R.minimal.1.1 R.z
  have ha : Absorbs Z H := by
    intro B hb T ht
    obtain ⟨X,hX,rfl⟩ := Finset.mem_image.mp ht
    refine Finset.mem_image.mpr ⟨_,habs B (hz hb) X hX,?_⟩
    unfold f
    rw [Finset.union_inter_distrib_right,Finset.inter_eq_left.mpr (hv B hb)]
  have hKH : K⊆H := Finset.image_subset_image C.sub
  have hsmall : ∀ A∈H,A.card≤4 → A∈K := by
    intro A hA hc'
    obtain ⟨T,hT,rfl⟩ := Finset.mem_image.mp hA
    rcases C.part T hT with h|h|⟨q,hq,h⟩
    · subst T
      have heq : f C.top=V := Finset.inter_eq_right.mpr (fun x hx=>C.topFull x hx)
      rw [heq] at hc'
      omega
    · exact Finset.mem_image_of_mem f h
    · subst T
      have ht : 5≤(f (C.Q q)).card :=
        nine_threshold_75_v53 R C hz hv (Finset.Subset.refl V) hfreq q hq
      omega
  have hmiss : ∀ x∈V, ∃ A∈H,A∉K ∧ x∉A := by
    intro x hx
    have hQ := C.threshold x hx
    refine ⟨_,Finset.mem_image_of_mem f hQ.1,?_,fun h=>hQ.2.1 (Finset.mem_inter.mp h).1⟩
    intro h
    obtain ⟨T,hT,he⟩ := Finset.mem_image.mp h
    exact C.selectedNot x hx (inj (C.sub hT) hQ.1 he ▸ hT)
  have hs := Nine51.rank77 hu hsub hKH (by omega) (by omega) (by omega) hsmall hmiss hv hr (by omega) ha
  have hb : crownRankSum K = ∑ x∈V,freq C.K x := by
    unfold crownRankSum K
    rw [Finset.sum_image hi]
    exact trace_incidence_v50 C.K V
  have hcap : ∀ x∈M, freq (lower F R.z) x + freq C.K x ≤ 29 := by
    intro x hx
    have := basic_upper_frequency_budget habs C.sub C.threshold C.inj C.topMem
      C.topFull C.topNot C.selectedNot (fun _ hy=>root_varying_combined_cap R hy) (hM hx)
    change freq (lower F R.z) x + freq C.K x + R.d ≤ R.k at this
    omega
  have h := Finset.sum_le_sum hcap
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have hlost : (∑ x∈V\M,freq C.K x) ≤ ∑ _x∈V\M,(R.h-10) := by
    apply Finset.sum_le_sum
    intro x _
    have hlx : freq C.K x ≤ C.K.card := Finset.card_le_card (Finset.filter_subset _ _)
    omega
  have hcM : (V\M).card = 9-M.card := by
    have hh' : (V\M).card + M.card = V.card := Finset.card_sdiff_add_card_eq_card hM
    omega
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id,hcM] at hlost
  have hh' : (∑ x∈V\M,freq C.K x)+(∑ x∈M,freq C.K x) = ∑ x∈V,freq C.K x :=
    Finset.sum_sdiff hM
  rw [trace_incidence_v50]
  have he : K.card=R.h-10 := by omega
  rw [he] at hs
  have h5 : R.h-10+15=R.h+5 := by omega
  rw [h5] at hs
  omega

#print axioms nine_rank_cap_77_v54
end Frankl78
