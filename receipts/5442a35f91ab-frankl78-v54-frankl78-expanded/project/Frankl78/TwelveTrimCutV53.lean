import Frankl78.SinkLossV53
import Frankl78.TrimTangentV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3200000

noncomputable def twelveTrimCrownV53 (F : Family α) : Family α :=
  (actualCrownV23 F).filter (fun A=>10≤A.card)

noncomputable def twelveTrimResidualV53 (F : Family α) : Family α := F \ twelveTrimCrownV53 F

noncomputable def twelveShortRowsV53 (F : Family α) : Family α := actualCrownV23 F \ twelveTrimCrownV53 F

noncomputable def twelveTenRowsV53 (F : Family α) : Family α :=
  (actualCrownV23 F).filter (fun A=>A.card=10)

noncomputable def twelveTrimChargeV53 (F : Family α) (T A : Finset α) : ℕ :=
  if A∪T ∈ twelveTrimCrownV53 F then (if Disjoint A T then 4 else 1) else 0

theorem twelveTrim_upward_v53 (R : Root F) (hn : (activeGround F).card=12)
    {A B : Finset α} (ha : A∈twelveTrimCrownV53 F) (hb : B∈F) (hsub : A⊆B) :
    B∈twelveTrimCrownV53 F := by
  have h8 := (Finset.mem_filter.mp ha).2
  have hcard := Finset.card_le_card hsub
  by_cases hc : B∈actualCrownV23 F
  · exact Finset.mem_filter.mpr ⟨hc,by omega⟩
  have hB := actual_residual_rank_v50 R (Finset.mem_sdiff.mpr ⟨hb,hc⟩)
  have he : A=B := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact he ▸ ha

theorem twelveTrim_size_v53 (R : Root F) :
    (twelveTrimResidualV53 F).card = (actualResidualV25 F).card + (twelveShortRowsV53 F).card := by
  have ht : twelveTrimCrownV53 F ⊆ actualCrownV23 F := Finset.filter_subset _ _
  have h := Finset.card_sdiff_add_card_eq_card ht
  have hc := Finset.card_sdiff_add_card_eq_card (root_actual_crown_subset_v23 R)
  have he := Finset.card_sdiff_add_card_eq_card (Finset.Subset.trans ht (root_actual_crown_subset_v23 R))
  unfold twelveTrimResidualV53 actualResidualV25 twelveShortRowsV53
  omega

theorem twelveTrim_freq_v53 (R : Root F) (hn : (activeGround F).card=12)
    {x : α} (hx : x∈activeGround F) :
    freq (twelveTrimResidualV53 F) x + 12 ≤ R.k + (twelveShortRowsV53 F).card := by
  have ht : twelveTrimCrownV53 F ⊆ actualCrownV23 F := Finset.filter_subset _ _
  have h := freq_sdiff_exact_v8 ht x
  have hc := freq_sdiff_exact_v8 (root_actual_crown_subset_v23 R) x
  have he := freq_sdiff_exact_v8 (Finset.Subset.trans ht (root_actual_crown_subset_v23 R)) x
  have hp : freq F x+(impSuccV23 F x).card≤R.k := by
    by_cases h : 1≤(impSuccV23 F x).card
    · have ha := mem_activeGround.mp hx
      rw [source_common_eq_v23 ha] at h ⊢
      have := source_cost_v48 R ha h
      omega
    have := root_cap R x
    omega
  have hf := root_crown_freq_v23 R hx
  have hu : freq (twelveShortRowsV53 F) x ≤ (twelveShortRowsV53 F).card := Finset.card_filter_le _ _
  unfold twelveTrimResidualV53 twelveShortRowsV53 at *
  omega

theorem twelveTrim_shortfall_v53 (R : Root F) (hn : (activeGround F).card=12) :
    2*(twelveShortRowsV53 F).card + (twelveTenRowsV53 F).card + crownRankSum (actualCrownV23 F) ≤ 144 := by
  let B := actualCrownV23 F
  let U := activeGround F
  have ht : U∈B := Finset.mem_insert_self _ _
  have hU : U.card=12 := hn
  have hc : B.card=13 := (root_actual_crown_card_v23 R).trans (by omega)
  have hshort : B.filter (fun A=>A.card<10) = twelveShortRowsV53 F := by
    ext A
    simp only [B,twelveShortRowsV53,twelveTrimCrownV53,Finset.mem_filter,Finset.mem_sdiff,not_and]
    constructor
    · exact fun h => ⟨h.1,fun _ => not_le.mpr h.2⟩
    · exact fun h => ⟨h.1,lt_of_not_ge (h.2 h.1)⟩
  have hsum : (∑ A∈B, (2*(if A.card<10 then 1 else 0) +
      (if A.card=10 then 1 else 0) + A.card)) ≤ ∑ A∈B,(11+(if U=A then 1 else 0 : ℕ)) := by
    apply Finset.sum_le_sum
    intro A hA
    by_cases he : U=A
    · subst A
      simp [hU]
    have hs : A⊆U := crown_member_ground (root_actual_crown_subset_v23 R hA)
    have h9 : A.card<U.card := Finset.card_lt_card
      (Finset.ssubset_iff_subset_ne.mpr ⟨hs,Ne.symm he⟩)
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_add_distrib,
      ←Finset.mul_sum,Finset.sum_boole,Finset.sum_boole,Finset.sum_const,
      nsmul_eq_mul,Nat.cast_id,Nat.cast_id,Nat.cast_id,Finset.sum_ite_eq,if_pos ht,hc,hshort] at hsum
  exact hsum


theorem twelve_sink_loss_v53 (R : Root F) (hn : (activeGround F).card=12)
    (hk : 37≤R.k) (hh : R.h+9≤R.k) (hj : R.j=1)
    (hs : ∀ p, Active F p → (impSuccV23 F p).card≤1) :
    5*144+max 4 (7*(twelveShortRowsV53 F).card)+crownRankSum F ≤
       12*R.k+5*crownRankSum (actualCrownV23 F) ∧ crownRankSum (actualCrownV23 F)+1≤144 := by
  let U := activeGround F
  let I := U.filter (fun v=>2≤(impPredV23 F v).card)
  let f := fun p=>R.k-(5*(impSuccV23 F p).card+freq F p)
  have hL : twelveShortRowsV53 F ⊆ I.image (absenceV23 F) := by
    intro A ha
    obtain ⟨hA,hnot⟩ := Finset.mem_sdiff.mp ha
    have hsmall : A.card<10 := by
      by_contra! h
      exact hnot (Finset.mem_filter.mpr ⟨hA,h⟩)
    rcases Finset.mem_insert.mp hA with h|h
    · rw [h,hn] at hsmall; omega
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
    have h := Finset.card_sdiff_add_card_eq_card (missing_subset_ground_v23 hv)
    have hm : (missingV23 F v).card≤(impPredV23 F v).card+1 := Finset.card_insert_le _ _
    change (activeGround F \ missingV23 F v).card<10 at hsmall
    exact Finset.mem_image.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,by omega⟩,rfl⟩
  have hcharge : ∀ v∈I,7≤∑ p∈impPredV23 F v,f p := by
    intro v hv
    obtain ⟨p,hp,q,hq,hpq⟩ := Finset.one_lt_card.mp (Finset.mem_filter.mp hv).2
    have hP := mem_activeGround.mp (mem_impPred_v23.mp hp).1
    have hQ := mem_activeGround.mp (mem_impPred_v23.mp hq).1
    have h := shared_loss_v53 R (by omega) hs hpq hP hQ (mem_impPred_v23.mp hp).2 (mem_impPred_v23.mp hq).2
    have h1 := hs p hP
    have h2 := hs q hQ
    have hsub : ({p,q}:Finset α)⊆impPredV23 F v :=
      Finset.insert_subset hp (Finset.singleton_subset_iff.mpr hq)
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun _ _ _=>Nat.zero_le _))
    rw [Finset.sum_pair hpq]
    unfold f;omega
  have hsum : 7*(twelveShortRowsV53 F).card≤∑ p∈U,f p := by
    have hd : ∀ v∈I,∀ w∈I,v≠w→Disjoint (impPredV23 F v) (impPredV23 F w) := by
      intro v hv w hw hne
      apply Finset.disjoint_left.mpr
      intro p hp hq
      have h1 := hs p (mem_activeGround.mp (mem_impPred_v23.mp hp).1)
      exact hne (Finset.card_le_one.mp h1 v (mem_impSucc_v23.mpr
        ⟨(Finset.mem_filter.mp hv).1,(mem_impPred_v23.mp hp).2⟩) w (mem_impSucc_v23.mpr
        ⟨(Finset.mem_filter.mp hw).1,(mem_impPred_v23.mp hq).2⟩))
    have hsub : I.biUnion (impPredV23 F)⊆U := by
      intro p hp
      obtain ⟨v,_,h⟩ := Finset.mem_biUnion.mp hp
      exact (mem_impPred_v23.mp h).1
    have hw := Finset.sum_le_sum_of_subset_of_nonneg (f:=f) hsub (fun _ _ _=>Nat.zero_le _)
    rw [Finset.sum_biUnion (fun v hv w hw hne=>hd v hv w hw hne)] at hw
    have hh := (Finset.sum_le_sum hcharge).trans hw
    rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hh
    have := (Finset.card_le_card hL).trans Finset.card_image_le
    omega
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hz1 : (impSuccV23 F R.z).card=1 := by rw [source_common_eq_v23 R.zActive]; exact hj
  have hz2 : 4≤∑ p∈U,f p := by
    apply le_trans _ (Finset.single_le_sum (f:=f) (fun _ _=>Nat.zero_le _) hz)
    have hh' : R.h=freq F R.z := upper_card F R.z
    unfold f;omega
  have hlocal : ∀ p∈U,5*(impSuccV23 F p).card+freq F p+f p≤R.k := by
    intro p hp
    have := source_loss_v53 R hs (mem_activeGround.mp hp)
    unfold f;omega
  have hr : crownRankSum (actualCrownV23 F)=∑ x∈U,freq (actualCrownV23 F) x :=
    crown_incidence_identity (fun _ hx => crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx => crown_member_ground hx)
  have hd := Finset.sum_congr (s₁:=U) rfl (fun _ hx => root_crown_freq_v23 R hx)
  change _ = ∑ _x∈U,U.card at hd
  rw [Finset.sum_add_distrib,←hr,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,←pow_two] at hd
  have h := Finset.sum_le_sum hlocal
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib,←Finset.mul_sum,←hf,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have hl := Finset.single_le_sum (f:=fun p=>(impSuccV23 F p).card)
    (fun _ _=>Nat.zero_le _) hz
  change (impSuccV23 F R.z).card ≤ ∑ p∈U,(impSuccV23 F p).card at hl
  rw [show U.card=12 from hn] at h
  rw [show U.card=12 from hn] at hd
  omega

#print axioms twelve_sink_loss_v53
end Frankl78
