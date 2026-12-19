import Frankl78.NineCapV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2000000

/-- With only two nonempty common traces, the proper trace and the full
trace force an implication chain. The two gaps saturate the frequency cap. -/
theorem nine_two_trace_75_v53 (R : Root F) (hk : R.k=37) (hj : 2≤R.j) :
    let J := rootCommon F R.z
    let A := lower F R.z
    let Y := A.filter (fun B => (B∩J).Nonempty)
    (Y.image (fun T => T∩J)).card=2 → R.g+5≤Y.card ∧ R.h+Y.card≤37 := by
  intro J A Y hI
  let I := Y.image (fun T=>T∩J)
  let G := fullTrace A J
  have hJ : J.Nonempty := Finset.card_pos.mp (show 0<J.card from lt_of_lt_of_le (by decide) hj)
  have hG : 5≤G.card := root_g_ge_five R
  have hfull : J∈I := by
    obtain ⟨T,ht⟩ := Finset.card_pos.mp (show 0<G.card by omega)
    obtain ⟨ha,hs⟩ := Finset.mem_filter.mp ht
    have he : T∩J=J := Finset.inter_eq_right.mpr hs
    exact Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ha,he.symm ▸ hJ⟩,he⟩
  have hproper : ∃ S∈I,S≠J := by
    by_contra! h
    have hs : I ⊆ {J} := fun _ hx=>Finset.mem_singleton.mpr (h _ hx)
    have hc := Finset.card_le_card hs
    rw [Finset.card_singleton] at hc
    change I.card=2 at hI
    omega
  obtain ⟨S,hS,hne⟩ := hproper
  have heq : ({S,J}: Family α) = I := by
    apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hS (Finset.singleton_subset_iff.mpr hfull))
    change I.card=2 at hI
    simp [hne,hI]
  have hs : S ⊆ J ∧ S.Nonempty := by
    obtain ⟨T,ht,rfl⟩ := Finset.mem_image.mp hS
    exact ⟨Finset.inter_subset_right,(Finset.mem_filter.mp ht).2⟩
  obtain ⟨x,hx⟩ := hs.2
  have hxJ := hs.1 hx
  obtain ⟨y,hy,hyS⟩ := Finset.not_subset.mp (show ¬J⊆S from fun h=>hne (Finset.Subset.antisymm hs.1 h))
  have hall : ∀ T∈Y,x∈T ∧ (y∈T → J⊆T) := by
    intro T ht
    have h : T∩J∈I := Finset.mem_image.mpr ⟨T,ht,rfl⟩
    rw [←heq,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with h|h
    · exact ⟨(Finset.mem_inter.mp (show x∈T∩J from h.symm ▸ hx)).1,
        fun hyT=>False.elim (hyS (h ▸ Finset.mem_inter.mpr ⟨hyT,hy⟩))⟩
    exact ⟨(Finset.mem_inter.mp (show x∈T∩J from h.symm ▸ hxJ)).1,fun _=>Finset.inter_eq_right.mp h⟩
  have hf : ∀ i∈J, freq A i+R.h=freq F i := by
    intro i hi
    obtain ⟨hn,_,ha⟩ := root_common_mem.mp hi
    have hcol : column (upper F R.z) i=upper F R.z := by
      ext T
      exact ⟨fun h=>(Finset.mem_filter.mp h).1,fun h=>Finset.mem_filter.mpr ⟨h,ha T h⟩⟩
    have hi' := lower_upper_freq_identity F hn
    have hu : freq (upper F R.z) i=R.h := by unfold freq;rw [hcol];rfl
    rw [hu] at hi'
    exact hi'
  have hcolx : column A x=Y :=
    Finset.Subset.antisymm (fun _ ht=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,
      ⟨x,Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp ht).2,hxJ⟩⟩⟩)
      (fun T ht=>Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,(hall T ht).1⟩)
  have hcoly : column A y=G := by
    apply Finset.Subset.antisymm
    · intro T ht
      obtain ⟨ha,hyT⟩ := Finset.mem_filter.mp ht
      have hm : T∈Y := Finset.mem_filter.mpr ⟨ha,⟨y,Finset.mem_inter.mpr ⟨hyT,hy⟩⟩⟩
      exact Finset.mem_filter.mpr ⟨ha,(hall T hm).2 hyT⟩
    intro T ht
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp ht).1,(Finset.mem_filter.mp ht).2 hy⟩
  have himp : ProperImpliesV23 F y x := by
    refine ⟨fun e=>hyS (e.symm ▸ hx),?_⟩
    intro T ht hyT
    by_cases hz : R.z∈T
    · have hu : T.erase R.z ∈ upper F R.z :=
        Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,hz⟩,rfl⟩
      exact (Finset.mem_erase.mp ((root_common_mem.mp hxJ).2.2 _ hu)).2
    exact (hall T (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨ht,hz⟩,
      ⟨y,Finset.mem_inter.mpr ⟨hyT,hy⟩⟩⟩)).1
  have hgap := root_imp_gap_v23 R (root_common_mem.mp hy).2.1 himp
  have hcap := root_cap R x
  have hx' := hf x hxJ
  have hy' := hf y hy
  unfold freq at hx' hy'
  rw [hcolx] at hx'
  rw [hcoly] at hy'
  change Y.card+R.h=freq F x at hx'
  change G.card+R.h=freq F y at hy'
  change G.card+5≤Y.card ∧ R.h+Y.card≤37
  omega

#print axioms nine_two_trace_75_v53
end Frankl78
