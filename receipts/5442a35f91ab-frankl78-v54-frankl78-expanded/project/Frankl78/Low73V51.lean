import Frankl78.CoverFourV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3000000

theorem Low51.cover_scalar {k t j d p h g : ℕ} (hk : k≤38) (hh : h+j+g+t=k+1)
    (hg : 5≤g) (ht : 4≤t)
    (hd : (d=4 ∧ 13≤h ∧ 6≤j ∧ k+t≤p+4) ∨ (d=5 ∧ 16≤h ∧ 5≤j ∧ k+t≤p+12))
    (hb : p≤3*t ∨ (p+6≤4*t ∧ (p+10≤4*t ∨ 2*p+8≤7*t)) ∨
      ∃ m, 5≤m ∧ m≤j ∧ p+m.choose 2+2*m.choose 3≤m*t) :
    (k=37 ∧ d=5 ∧ j=5 ∧ h=16 ∧ g=5) ∨
    (k=38 ∧ ((d=4 ∧ j=6 ∧ h=13 ∧ g=5) ∨
      (d=5 ∧ 5≤j ∧ j+h+g≤27))) := by
  rcases hb with h | h | ⟨m,hm,hj,hs⟩
  · omega
  · omega
  have h17 : m≤17 := by omega
  interval_cases m <;> norm_num [Nat.choose] at hs <;> omega

/-- For at least eleven active coordinates, a low-dimensional root
can occur only at 75 or 77 rows, on the indicated narrow bands. -/
theorem root_low_end_v51 (R : Root F) (hn : 11≤(activeGround F).card)
    (hk : R.k≤38) (hd : R.d≤5) :
    (R.k=37 ∧ R.d=5 ∧ R.j=5 ∧ R.h=16 ∧ R.g=5) ∨
    (R.k=38 ∧ ((R.d=4 ∧ R.j=6 ∧ R.h=13 ∧ R.g=5) ∨
      (R.d=5 ∧ 5≤R.j ∧ R.j+R.h+R.g≤27))) := by
  have eq := root_n_identity R
  have h13 := root_min_frequency R
  have h4 : 4≤R.d := by
    apply Classical.byContradiction
    intro h
    have he := root_strict_power_bound R
    have hu : 2^R.d ≤ 8 := Nat.pow_le_pow_right (by decide : 0<2) (show R.d ≤ 3 by omega)
    omega
  have hg := root_g_ge_five R
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  have ht4 := root_slack_four_v16 R t (by omega) ht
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
  have data : (R.d=4 ∧ 13≤R.h ∧ 6≤R.j ∧ R.k+t≤P.card+4) ∨
      (R.d=5 ∧ 16≤R.h ∧ 5≤R.j ∧ R.k+t≤P.card+12) := by
    by_cases hd4 : R.d=4
    · rw [hv,hd4] at hC htot
      norm_num [Nat.choose] at hC htot
      left
      omega
    · have hd5 : R.d=5 := by omega
      have := root_near_saturation_v13 R (by omega)
      rw [hv,hd5] at hC htot
      norm_num [Nat.choose] at hC htot
      right
      omega
  have hu : UC A := lower_UC R.minimal.1.1 R.z
  have h0 : ∅∈A := Finset.mem_filter.mpr ⟨R.emptyMember,by simp⟩
  have hpair : ∀ i∈J, 5≤(physicalSources A i).card := by
    intro i hi
    exact common_five_sources R.minimal R.supportMinimal R.k R.size
      (root_common_mem.mp hi).2.1 (hc i hi).1 (hc i hi).2
  have hinj := common_threshold_injective R.minimal.1 R.supportMinimal R.zActive J hc Q hQ
  have hb := Low51.cover_bound hQ hinj hbudget hu h0 hpair (show 5≤R.j by omega)
  exact Low51.cover_scalar hk ht hg ht4 data hb

theorem root_no_low_73_v51 (R : Root F) (hn : 11≤(activeGround F).card)
    (hk : R.k≤36) : 6≤R.d := by
  by_contra! hd
  have := root_low_end_v51 R hn (by omega) (by omega)
  omega

#print axioms root_low_end_v51
#print axioms root_no_low_73_v51
end Frankl78
