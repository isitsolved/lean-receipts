import Frankl78.LowScalarV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 5000000

/-- Proper row lower bounds and the weighted incidence constraints apply
independently of the size of the root. -/
theorem root_low_data_v51 (R : Root F) (hd : R.d≤5)
    (t : ℕ) (ht : R.h+R.j+R.g+t=R.k+1) :
    ∃ p, (R.d=4 ∧ R.k+t≤p+4 ∨ R.d=5 ∧ R.k+t≤p+12) ∧
      (3*t<p → ∃ s m r, Low51.Scalar R.j t p s m r) := by
  have h13 := root_min_frequency R
  have hdlo : 4≤R.d := by
    by_contra! h
    have he := root_strict_power_bound R
    have hu : 2^R.d ≤ 8 := Nat.pow_le_pow_right (by decide : 0<2) (show R.d ≤ 3 by omega)
    omega
  let J := rootCommon F R.z
  let V := rootVarying F R.z
  let A := lower F R.z
  let C := (crownTriplesV22 F).filter (fun T => T ⊆ V)
  let G := fullTrace A J
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember R.z J
  let S := selected J Q
  let P := properUnselected A J Q
  have hc : ∀ q∈J, q≠R.z ∧ ∀ T∈upper F R.z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hbudget : ∀ q∈J, freq P q≤t := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal R.zActive R.k R.size J hc Q hQ hq
    change R.h+R.j+R.g+freq P q≤R.k+1 at h
    omega
  let D := V.powersetCard 4
  let E := V.powersetCard 5
  have hv : V.card = R.d := rfl
  have hC : C.card * (V.card-3) ≤ V.card.choose 4 * 2 :=
    triple_four_incidence_v49 (fun _ h => no_three_in_four_v49 R h) V
  have hD : D.card = V.card.choose 4 := Finset.card_powersetCard _ _
  have hE : E.card = V.card.choose 5 := Finset.card_powersetCard _ _
  have hS : S.card ≤ R.j := Finset.card_image_le
  have hG : G.card = R.g := rfl
  have hsub : A ⊆ ((G ∪ S) ∪ P) ∪ insert ∅ (C ∪ D ∪ E) := by
    intro T htA
    by_cases hJ : J ⊆ T
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htA,hJ⟩)))
    by_cases hs : T ∈ S
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hs))
    by_cases hne : (T ∩ J).Nonempty
    · exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨htA,hne,hJ,hs⟩))
    apply Finset.mem_union_right
    obtain ⟨hf,hz⟩ := Finset.mem_filter.mp htA
    have htv : T ⊆ V := by
      intro x hx
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr
        ⟨fun e => hz (e ▸ hx),crown_member_ground hf hx⟩,?_⟩
      exact fun hj => hne ⟨x,Finset.mem_inter.mpr ⟨hx,hj⟩⟩
    apply Finset.mem_insert.mpr
    by_cases h0 : T=∅
    · exact Or.inl h0
    right
    have hmin := root_nonempty_rank_three R hf h0
    have hmax := Finset.card_le_card htv
    simp only [C,D,E,crownTriplesV22,Finset.mem_filter,Finset.mem_union,Finset.mem_powersetCard,
      hf,htv,true_and,and_true]
    omega
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_union_le (G ∪ S) P
  have h3 := Finset.card_union_le G S
  have h4 := Finset.card_insert_le (∅ : Finset α) (C ∪ D ∪ E)
  have h5 := Finset.card_union_le (C ∪ D) E
  have h6 := Finset.card_union_le C D
  have hl : A.card + R.h = 2*R.k+1 := root_lower_card R
  have htot : 2*R.k+1 ≤ R.h+R.j+R.g+P.card+1+C.card+V.card.choose 4+V.card.choose 5 := by omega
  refine ⟨P.card,?_,Low51.scalar (lower_UC R.minimal.1.1 _)
    (Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩) hQ hbudget⟩
  by_cases hd4 : R.d=4
  · rw [hv,hd4] at hC htot
    norm_num [Nat.choose] at hC htot
    left
    omega
  · have hd5 : R.d=5 := by omega
    rw [hv,hd5] at hC htot
    norm_num [Nat.choose] at hC htot
    right
    omega

theorem root_no_low_67_v51 (R : Root F) (hn : 11≤(activeGround F).card)
    (hk : R.k=33) : 6≤R.d := by
  have eq := root_n_identity R
  have h13 := root_min_frequency R
  by_contra! hd
  have hg := root_g_ge_five R
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  have ht4 := root_slack_four_v16 R t (by omega) ht
  obtain ⟨p,hp,hs⟩ := root_low_data_v51 R (by omega) t ht
  have hh : R.d=5 → 16≤R.h := by
    intro h
    have := root_near_saturation_v13 R (by omega)
    omega
  obtain ⟨s,m,r,hc⟩ := hs (by omega)
  exact Low51.scalar_67 hc ht4 (by omega)

theorem root_no_five_69_v51 (R : Root F) (hn : 11≤(activeGround F).card)
    (hk : R.k=34) (hd : R.d=5) : False := by
  have eq := root_n_identity R
  have hh := root_near_saturation_v13 R (by omega)
  have hg := root_g_ge_five R
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  have ht4 := root_slack_four_v16 R t (by omega) ht
  obtain ⟨p,hp,hs⟩ := root_low_data_v51 R (by omega) t ht
  obtain ⟨s,m,r,hc⟩ := hs (by omega)
  exact Low51.scalar_67 hc ht4 (by omega)

#print axioms root_low_data_v51
#print axioms root_no_low_67_v51
#print axioms root_no_five_69_v51
end Frankl78
