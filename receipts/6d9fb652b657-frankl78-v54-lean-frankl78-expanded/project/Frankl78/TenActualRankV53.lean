import Frankl78.TenLossV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem varying_unused_v53 (R : Root F) (C : RootUpperData R)
    {x : α} (hx : x∈rootVarying F R.z) :
    R.d+freq C.K x≤freq (upper F R.z) x+(impSuccV23 F x).card := by
  let V := rootVarying F R.z
  let P := V \ impSuccV23 F x
  have hp : x∈P := Finset.mem_sdiff.mpr ⟨hx,fun h=>(mem_impSucc_v23.mp h).2.1 rfl⟩
  have hpv : P⊆V := Finset.sdiff_subset
  have hmin : ∀ y∈P,C.Q y⊆C.Q x→C.Q y=C.Q x := by
    intro y hy h
    by_cases hxy : x=y
    · rw [hxy]
    have hyV := hpv hy
    have hyt := C.threshold y hyV
    have hxmiss : x∉C.Q y := fun hm=>(C.threshold x hx).2.1 (h hm)
    have hyz := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hyV).1).1
    have hxz := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).1
    have himp : ProperImpliesV23 F x y := by
      refine ⟨hxy,?_⟩
      intro T ht hxt
      apply Classical.byContradiction
      intro hyt'
      by_cases hz : R.z∈T
      · have hu : T.erase R.z∈upper F R.z :=
          Finset.mem_image.mpr ⟨T,Finset.mem_filter.mpr ⟨ht,hz⟩,rfl⟩
        exact hxmiss (hyt.2.2 _ hu (fun h=>hyt' (Finset.mem_erase.mp h).2)
          (Finset.mem_erase.mpr ⟨hxz,hxt⟩))
      have hu := cut_absorbs R.minimal.1.1 R.z T (Finset.mem_filter.mpr ⟨ht,hz⟩) _ hyt.1
      exact hxmiss (hyt.2.2 _ hu (by simp [hyt',hyt.2.1]) (Finset.mem_union_left _ hxt))
    exact False.elim ((Finset.mem_sdiff.mp hy).2 (mem_impSucc_v23.mpr
      ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hyV).1).2,himp⟩))
  have h := minimal_threshold_frequency_lower hp C.sub (R:=C.Q)
    (fun y hy=>C.threshold y (hpv hy)) (fun _ hy _ hw=>C.inj (hpv hy) (hpv hw)) hmin C.topMem
    (fun y hy=>C.topFull y (hpv hy)) C.topNot (fun y hy=>C.selectedNot y (hpv hy))
  have hle : R.d≤P.card+(impSuccV23 F x).card := by
    have hu : V⊆P∪impSuccV23 F x := by
      intro y hy
      by_cases h' : y∈impSuccV23 F x
      · exact Finset.mem_union_right _ h'
      exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy,h'⟩)
    exact (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
  omega

theorem ten_actual_rank_v53 (R : Root F) (_hk : R.k=37) (hd : R.d=10) (hj : R.j=2)
    (hh : R.h=28) (C : RootUpperData R) :
    let V := rootVarying F R.z
    let A := lower F R.z
    crownRankSum A + (∑ x∈V,freq C.K x) + 17 ≤ crownRankSum (actualResidualV25 F) := by
  intro V A
  let U := activeGround F
  let J := rootCommon F R.z
  let B := actualCrownV23 F
  have hn : U.card=13 := by have := root_n_identity R;unfold U;omega
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hz1 : (impSuccV23 F R.z).card=2 := by rw [source_common_eq_v23 R.zActive]; exact hj
  have hr : crownRankSum B=∑ x∈U,freq B x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground hx)
  have ha : crownRankSum A=∑ x∈U,freq A x :=
    crown_incidence_identity (fun _ hx=>crown_member_ground (Finset.mem_filter.mp hx).1)
  have hv : U.filter (fun x=>x∈V)=V :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (fun x hx=>
      (Finset.mem_erase.mp (Finset.mem_sdiff.mp hx).1).2))
  have hJ : U.filter (fun x=>x∈J)=J :=
    Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr (fun x hx=>
      mem_activeGround.mpr (root_common_mem.mp hx).2.1))
  have htotal : ∀ x∈U, freq A x + (if x∈V then freq C.K x else 0) + freq B x +
      18*(if x∈J then 1 else 0) + (if R.z=x then 20 else 0) ≤ freq F x+3 := by
    intro x hx
    have hc : freq B x+(impSuccV23 F x).card=13 := (root_crown_freq_v23 R hx).trans hn
    by_cases he : R.z=x
    · subst x
      have h0 : freq A R.z=0 := freq_eq_zero_of_not_active (by
        rintro ⟨T,ht,hT⟩;exact (Finset.mem_filter.mp ht).2 hT)
      have h1 : R.z∉V := fun h=>(Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
      have h2 : R.z∉J := fun h=>(root_common_mem.mp h).1 rfl
      have h3 : freq F R.z=28 := (upper_card F R.z).symm.trans hh
      rw [if_neg h1,if_neg h2,if_pos rfl]
      omega
    rw [if_neg he]
    have hfr : freq A x+freq (upper F R.z) x=freq F x := lower_upper_freq_identity F (Ne.symm he)
    by_cases hxJ : x∈J
    · have hnot : x∉V := fun h=>(Finset.mem_sdiff.mp h).2 hxJ
      have hcol : column (upper F R.z) x=upper F R.z := by
        ext T
        exact ⟨fun h=>(Finset.mem_filter.mp h).1,fun h=>Finset.mem_filter.mpr
          ⟨h,(root_common_mem.mp hxJ).2.2 _ h⟩⟩
      have hh' : freq (upper F R.z) x=28 := by unfold freq;rw [hcol];exact hh
      rw [if_neg hnot,if_pos hxJ];omega
    have hxV : x∈V := Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨(Ne.symm he),hx⟩,hxJ⟩
    have := varying_unused_v53 R C hxV
    rw [if_pos hxV,if_neg hxJ];omega
  have h := Finset.sum_le_sum htotal
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_ite_eq,if_pos hz,Finset.sum_const,
    nsmul_eq_mul,Nat.cast_id,←ha,←hr,←hf] at h
  rw [←Finset.sum_filter,hv,Finset.sum_boole,Nat.cast_id,hJ,hn,show J.card=2 from hj] at h
  have he : crownRankSum (actualResidualV25 F)+crownRankSum B=crownRankSum F :=
    Finset.sum_sdiff (f:=Finset.card) (root_actual_crown_subset_v23 R)
  omega
#print axioms ten_actual_rank_v53
end Frankl78
