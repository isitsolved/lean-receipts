import Frankl78.Successors75V53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3200000

theorem eleven_zero_loss_v53 (R : Root F) (hn : (activeGround F).card=11)
    (hh : R.h+9≤R.k) (hj : R.j=0)
    (hsucc : ∀ p, Active F p → 5*(impSuccV23 F p).card+freq F p≤R.k) :
    5*121+8+crownRankSum F ≤ 11*R.k+5*crownRankSum (actualCrownV23 F) ∧
      crownRankSum (actualCrownV23 F)≤121 := by
  let U := activeGround F
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hz1 : (impSuccV23 F R.z).card=0 := by rw [source_common_eq_v23 R.zActive]; exact hj
  have hlocal : ∀ p∈U, 5*(impSuccV23 F p).card + freq F p +
      (if R.z=p then 8 else 0) ≤ R.k := by
    intro p hp
    have ha := mem_activeGround.mp hp
    have h1 := hsucc p ha
    by_cases h : R.z=p
    · subst p
      have hh' : R.h=freq F R.z := upper_card F R.z
      rw [if_pos rfl]; omega
    rw [if_neg h]
    omega
  have hr : crownRankSum (actualCrownV23 F)=∑ x∈U,freq (actualCrownV23 F) x :=
    crown_incidence_identity (fun _ hx => crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx => crown_member_ground hx)
  have hd := Finset.sum_congr (s₁:=U) rfl (fun _ hx => root_crown_freq_v23 R hx)
  change _ = ∑ _x∈U,U.card at hd
  rw [Finset.sum_add_distrib,←hr,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←pow_two] at hd
  have h := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←hf,
      Finset.sum_ite_eq,if_pos hz,Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have hl := Finset.single_le_sum (f:=fun p=>(impSuccV23 F p).card)
    (fun _ _=>Nat.zero_le _) hz
  change (impSuccV23 F R.z).card ≤ ∑ p∈U,(impSuccV23 F p).card at hl
  rw [show U.card=11 from hn] at h
  rw [show U.card=11 from hn] at hd
  omega

theorem root_eleven_zero_v53 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=37 ∨ R.k=38) (hh : R.h+9≤R.k) (hj : R.j=0)
    (hsucc : ∀ p, Active F p → 5*(impSuccV23 F p).card+freq F p≤R.k) : False := by
  let B := elevenTrimCrownV51 F
  let G := (F.erase ∅) \ B
  let L := elevenShortRowsV51 F
  have h9 : ∀ A∈B,9≤A.card := fun _ h=>(Finset.mem_filter.mp h).2
  have hsub : B⊆actualCrownV23 F := Finset.filter_subset _ _
  have hb : B⊆F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨?_,root_actual_crown_subset_v23 R (hsub hA)⟩
    exact Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by have := h9 A hA; omega))
  have hcard : L.card+B.card=12 :=
    (Finset.card_sdiff_add_card_eq_card hsub).trans ((root_actual_crown_card_v23 R).trans (by omega))
  have hr : crownRankSum (actualCrownV23 F)≤8*L.card+crownRankSum B := by
    have he : (∑ A∈L,A.card)+crownRankSum B=crownRankSum (actualCrownV23 F) :=
      Finset.sum_sdiff (f:=Finset.card) hsub
    have h : (∑ A∈L,A.card) ≤ ∑ _A∈L,(8:ℕ) := by
      apply Finset.sum_le_sum
      intro A ha
      obtain ⟨hm,hb'⟩ := Finset.mem_sdiff.mp ha
      by_contra! h
      exact hb' (Finset.mem_filter.mpr ⟨hm,h⟩)
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
    omega
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  have hz : (∑ A∈B,highFeeV49 A)=0 := by
    apply Finset.sum_eq_zero
    intro A ha
    have := h9 A ha
    unfold highFeeV49
    split <;> omega
  rw [hz,add_zero] at ht
  obtain ⟨hq,hq'⟩ := root_quad_cut_v49 R B hb h9
  obtain ⟨h1,h2⟩ := eleven_zero_loss_v53 R hn hh hj hsucc
  have h3 := elevenTrim_shortfall_v51 R hn
  let C := crownTriplesV22 G
  have hC : C⊆crownTriplesV22 F := by
    intro T ht'
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht'
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,hc⟩
  change 2*L.card+(elevenNineRowsV51 F).card+crownRankSum (actualCrownV23 F)≤121 at h3

  let W := G.filter (fun A=>A.card=4)
  have hw : ∀ T∈W,T∈F ∧ T.card=4 := by
    intro T ht'
    obtain ⟨hm,hc⟩ := Finset.mem_filter.mp ht'
    exact ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp hm).1).2,hc⟩
  have hsum : (∑ A∈G,(A.card-5))=(∑ A∈G,(A.card-4))-(G.filter (fun A=>5≤A.card)).card := by
    have h : (∑ A∈G,((A.card-5)+(if 5≤A.card then 1 else 0)))=(∑ A∈G,(A.card-4)) := by
      apply Finset.sum_congr rfl
      intro A _
      split_ifs <;> omega
    rw [Finset.sum_add_distrib,Finset.sum_boole,Nat.cast_id] at h
    omega
  have htan := trim_quad_tangent_v53 R hn (by omega) hw 14
  dsimp only at htan
  unfold G B at hsum
  rw [hsum] at htan
  exact trim_end_v53 _ _ _ _ L.card (elevenNineRowsV51 F).card R.k hk
    (by omega) (by omega) (by omega) hle ht hq hq'
    (eleven_trim_weight_v53 R hn hk hC) htan

#print axioms root_eleven_zero_v53
end Frankl78
