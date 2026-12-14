import Frankl78.NineBudgetV49
import Frankl78.FiftyV48

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- Any active cut with at least four common entries costs eight more than its outdegree. -/
theorem source_cost_four_plus_v49 (R : Root F) {z : α} (hz : Active F z)
    (hj : 4 ≤ (rootCommon F z).card) :
    freq F z + (rootCommon F z).card + 8 ≤ R.k := by
  classical
  by_contra hn
  let J := rootCommon F z
  let A := lower F z
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember z J
  have hc : ∀ q∈J, q≠z ∧ ∀ T∈upper F z, q∈T := by
    intro q hq
    exact ⟨(root_common_mem.mp hq).1,(root_common_mem.mp hq).2.2⟩
  have hpairs : ∀ q∈J, 5≤(physicalSources A q).card := by
    intro q hq
    exact common_five_sources R.minimal R.supportMinimal R.k R.size
      (root_common_mem.mp hq).2.1 (hc q hq).1 (hc q hq).2
  have hJ : 4 ≤ J.card := hj
  change ¬freq F z + J.card + 8 ≤ R.k at hn
  have hD : lower F z ∩ upper F z ⊆ fullTrace (lower F z) J := by
    intro B hB
    obtain ⟨hBA,hBH⟩ := Finset.mem_inter.mp hB
    exact Finset.mem_filter.mpr ⟨hBA,fun q hq => (hc q hq).2 B hBH⟩
  have h5 := le_trans (root_pairs R z hz) (Finset.card_le_card hD)
  have hbudget : ∀ q∈J, freq (properUnselected A J Q) q≤3 := by
    intro q hq
    have h := actual_common_trace_budget R.minimal.1 R.supportMinimal hz R.k R.size J hc Q hQ hq
    rw [upper_card] at h
    dsimp only [A]
    omega
  have ha : ∀ p∈J, ∀ q∈J, Q p⊆Q q → p=q := by
    intro p hp q hq hs
    by_contra hne
    have hC : ∀ r∈({q}:Finset α), r∈J ∧ r≠p ∧ Q p⊆Q r ∧ Q r⊆Q q := by
      intro r hr
      have he := Finset.mem_singleton.mp hr
      subst r
      exact ⟨hq,Ne.symm hne,hs,fun _ h=>h⟩
    have hchain : ∀ r∈({q}:Finset α), ∀ s∈({q}:Finset α), Q r⊆Q s ∨ Q s⊆Q r := by
      intro r hr s hs'
      have er := Finset.mem_singleton.mp hr
      have es := Finset.mem_singleton.mp hs'
      subst r; subst s
      exact Or.inl (fun _ h=>h)
    have h := common_chain_budget hQ hp hq hs ({q}:Finset α) hC hchain
      (fun r hr=>hpairs r (hC r hr).1)
    have hcap := hbudget p hp
    simp only [Finset.card_singleton,mul_one] at h
    dsimp only [A] at hcap; omega
  obtain ⟨I,hIJ,hIc⟩ := select_card_subset_v6 J 4 (by omega)
  have hdown : ∀ i∈I, ∀ q∈J, Q q⊆Q i → q∈I := by
    intro i hi q hq hs
    have he := ha q hq i (hIJ hi) hs
    exact he.symm ▸ hi
  have hcard : Fintype.card ↥I=4 := by simpa using hIc
  let e : Fin 4 ≃ ↥I := (Fintype.equivFinOfCardEq hcard).symm
  let l : Fin 4→α := fun i => (e i).val
  have hl : Function.Injective l := by
    intro i j he
    exact e.injective (Subtype.ext he)
  have hI : Finset.univ.image l=I := by
    ext q
    constructor
    · intro hq
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
      exact (e i).property
    · intro hq
      obtain ⟨i,hi⟩ := e.surjective ⟨q,hq⟩
      exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  apply four_trace_actual_obstruction_v16 hI (fun i hi=>hQ i (hIJ hi))
    (fun i hi q hq=>ha i (hIJ hi) q (hIJ hq)) hl (lower_UC R.minimal.1.1 z)
  · intro i hi
    have h := freq_mono (ideal_proper_sub hQ hIJ hdown) i
    have hb := hbudget i (hIJ hi)
    dsimp only [A] at hb; omega
  · exact fun i hi=>hpairs i (hIJ hi)


theorem ten_local_budget_v49 (R : Root F) (hn : (activeGround F).card=10)
    {p : α} (hp : p∈activeGround F) :
    13*(impSuccV23 F p).card + 5*freq F p ≤ 5*R.k := by
  have ha := mem_activeGround.mp hp
  rw [source_common_eq_v23 ha]
  have hc := root_cap R p
  by_cases hj : 1≤(rootCommon F p).card
  · have hb := source_cost_v48 R ha hj
    have hi := root_dimension_identity ha
    have hpow : freq F p ≤ 2^(rootVarying F p).card := by
      rw [←upper_card,←Finset.card_powerset]
      apply Finset.card_le_card_of_injOn (fun T => T ∩ rootVarying F p)
      · intro T hT
        exact Finset.mem_powerset.mpr Finset.inter_subset_right
      · exact fun _ hT _ hU h => root_upper_projection_inj hT hU h
    have h13 := root_min_frequency R
    have hleast := R.zLeast p ha
    have hh : R.h=freq F R.z := upper_card F R.z
    have hd : 4≤(rootVarying F p).card := by
      by_contra! h
      have h8 : 2^(rootVarying F p).card ≤ 8 :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (show (rootVarying F p).card ≤ 3 by omega)
      omega
    by_cases h4 : 4≤(rootCommon F p).card
    · have hs := source_cost_four_plus_v49 R ha h4
      omega
    by_cases h2 : 2≤(rootCommon F p).card
    · have hs := source_cost_three_v49 R ha h2 (by omega)
      omega
    · omega
  · omega

/-- All absent-coordinate maxima contain at least six points.
The lower part has at least 26 distinct members and contains no pairs. -/
theorem absence_rank_six_v49 (R : Root F) {v : α} (hv : v ∈ activeGround F) :
    6 ≤ (absenceV23 F v).card := by
  let A := absenceV23 F v
  let G := lower F v
  have hA := root_absence_threshold_v23 R hv
  have hG : G ⊆ A.powerset := by
    intro T hT
    obtain ⟨hF,hvT⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_powerset.mpr (hA.2.2 T hF hvT)
  have h26 : 26 ≤ G.card := by
    have hc := Finset.card_filter_add_card_filter_not (s:=F) (fun T => v∈T)
    change freq F v + G.card = F.card at hc
    have hk := root_k_ge_25_v48 R
    have hcap := root_cap R v
    have hsize := R.size
    omega
  have h5 : 5 ≤ A.card := by
    have hpow := Finset.card_le_card hG
    rw [Finset.card_powerset] at hpow
    by_contra! h
    have h16 : 2^A.card ≤ 16 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (show A.card≤4 by omega)
    omega
  change 6 ≤ A.card
  by_contra! h
  have hA5 : A.card = 5 := by omega
  have hd : Disjoint G (A.powersetCard 2) := by
    apply Finset.disjoint_left.mpr
    intro T hT h2
    have hc := (Finset.mem_powersetCard.mp h2).2
    have hne : T ≠ ∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    have h3 := root_nonempty_rank_three R (Finset.mem_filter.mp hT).1 hne
    omega
  have hsub : G ∪ A.powersetCard 2 ⊆ A.powerset := by
    intro T hT
    rcases Finset.mem_union.mp hT with hT|hT
    · exact hG hT
    · exact Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
  have hc := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hd,Finset.card_powersetCard,Finset.card_powerset,hA5] at hc
  have h10 : Nat.choose 5 2 = 10 := by decide
  omega

theorem ten_budget_v49 (R : Root F) (hn : (activeGround F).card=10) :
    actualCrownV23 F ⊆ F.erase ∅ ∧ (∀ A∈actualCrownV23 F,6≤A.card) ∧
    (actualCrownV23 F).card=11 ∧ crownRankSum (actualCrownV23 F) ≤ 100 ∧
    1300 + 5*crownRankSum F ≤ 50*R.k + 13*crownRankSum (actualCrownV23 F) := by
  classical
  let U := activeGround F
  have hU : U.card=10 := hn
  have h6 : ∀ A∈actualCrownV23 F,6≤A.card := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|h
    · omega
    · obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp h
      exact absence_rank_six_v49 R hv
  have hb : actualCrownV23 F ⊆ F.erase ∅ := by
    intro A hA
    exact Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp
      (Finset.card_pos.mp (by have := h6 A hA; omega)),root_actual_crown_subset_v23 R hA⟩
  have hc : (actualCrownV23 F).card=11 := by rw [root_actual_crown_card_v23 R,hn]
  have hr : crownRankSum (actualCrownV23 F)=∑ x∈U,freq (actualCrownV23 F) x :=
    crown_incidence_identity (fun _ hx => crown_member_ground (root_actual_crown_subset_v23 R hx))
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx => crown_member_ground hx)
  have hd := Finset.sum_congr (s₁:=U) rfl (fun _ hx => root_crown_freq_v23 R hx)
  rw [Finset.sum_add_distrib,←hr,Finset.sum_const,hU,nsmul_eq_mul,Nat.cast_id] at hd
  have h := Finset.sum_le_sum (s:=U) (fun _ hx => ten_local_budget_v49 R hn hx)
  rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←hf,Finset.sum_const,hU,
    nsmul_eq_mul,Nat.cast_id] at h
  exact ⟨hb,h6,hc,by omega,by omega⟩

#print axioms ten_budget_v49
end Frankl78
