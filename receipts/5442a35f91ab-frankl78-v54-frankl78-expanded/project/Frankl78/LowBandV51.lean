import Frankl78.Low71CoreV51
import Frankl78.FourSingleV51
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

/-- A bound on the frequency of a least frequent coordinate in low dimensions. -/
theorem root_low_band_v51 (R : Root F) (hn : 11≤(activeGround F).card)
    (hk : 35≤R.k) (hd : R.d≤5) (t : ℕ) (ht : R.h+R.j+R.g+t=R.k+1) :
    (R.d=4 ∧ 19≤R.j+t) ∨ (R.d=5 ∧ 16≤R.j+t) := by
  have eq := root_n_identity R
  have h13 := root_min_frequency R
  by_contra! hbad
  have h4 : 4≤R.d := by
    apply Classical.byContradiction
    intro h
    have he := root_strict_power_bound R
    have hu : 2^R.d ≤ 8 := Nat.pow_le_pow_right (by decide : 0<2) (show R.d ≤ 3 by omega)
    omega
  have hg := root_g_ge_five R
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
  have data : (6≤R.j ∧ R.j+t≤18 ∧ 31+t≤P.card) ∨
      (5≤R.j ∧ R.j+t≤15 ∧ 23+t≤P.card) := by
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
  obtain ⟨hj',hs',hm,ht',_⟩ := Low51.core hQ hbudget hu h0 hpair ht4 data
  subst t
  change R.j=5 at hj'
  exact Low51.four_single hQ hbudget hu h0 hpair hj' (show 33≤P.card by omega) hs' hm

theorem root_low_73_v51 (R : Root F) (hn : 11≤(activeGround F).card)
    (hk : R.k=36) (hd : R.d≤5) :
    (R.d=4 ∧ R.h=13 ∧ R.g=5) ∨ (R.d=5 ∧ R.h=16 ∧ R.g=5) := by
  have eq := root_n_identity R
  have hg := root_g_ge_five R
  have h13 := root_min_frequency R
  obtain ⟨t,ht⟩ := root_common_slack R (by omega)
  rcases root_low_band_v51 R hn (by omega) hd t ht with ⟨hd4,h⟩ | ⟨hd5,h⟩
  · left
    omega
  · have := root_near_saturation_v13 R (by omega)
    right
    omega

#print axioms root_low_73_v51
end Frankl78
