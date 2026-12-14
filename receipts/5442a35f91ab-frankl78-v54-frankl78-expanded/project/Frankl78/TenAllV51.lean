import Frankl78.TenRootV51
import Frankl78.TenAllScalarV51
import Frankl78.WeightedFibreV51

/-! On ten points the refined triple weights exhaust the available
rank budget throughout the full range of normalized roots. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 4000000

theorem heavy_rows_cap_v51 :
    let G := (F.erase ∅) \ actualCrownV23 F
    (heavyRowsV51 F).card ≤ (G.filter (fun A=>5≤A.card)).card + (shortRowsV51 F).card := by
  let G := (F.erase ∅) \ actualCrownV23 F
  have hsub : heavyRowsV51 F ⊆ G.filter (fun A=>5≤A.card) ∪ shortRowsV51 F := by
    intro A hA
    obtain ⟨ha,h5⟩ := Finset.mem_filter.mp hA
    obtain ⟨hf,ht⟩ := Finset.mem_sdiff.mp ha
    by_cases hB : A∈actualCrownV23 F
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hB,ht⟩)
    have he : A≠∅ := Finset.nonempty_iff_ne_empty.mp (Finset.card_pos.mp (by omega))
    exact Finset.mem_union_left _ (Finset.mem_filter.mpr
      ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨he,hf⟩,hB⟩,h5.le⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem ten_charge_cap_v51 (R : Root F) (hn : (activeGround F).card=10)
    {C : Family α} (hs : C⊆crownTriplesV22 F) :
    (∑ A∈trimmedResidualV51 F, ∑ T∈C,trimmedChargeV51 F T A) ≤
      (heavyRowsV51 F).card*(C.card+6) + C.card*(4*(eightRowsV51 F).card) := by
  let L := (trimmedResidualV51 F).filter (fun A=>¬5<A.card)
  have hl : (∑ A∈L, ∑ T∈C,trimmedChargeV51 F T A) ≤ C.card*(4*(eightRowsV51 F).card) := by
    rw [Finset.sum_comm]
    have he : ∀ T∈C, (∑ A∈L,trimmedChargeV51 F T A) ≤ 4*(eightRowsV51 F).card :=
      fun _ h => trimmed_light_v51 (Finset.mem_filter.mp (hs h)).2
    have h := Finset.sum_le_sum he
    rwa [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at h
  have hc : ∀ A∈heavyRowsV51 F, (∑ T∈C,trimmedChargeV51 F T A) ≤ C.card+6 := by
    intro A hA
    obtain ⟨ha,h5⟩ := Finset.mem_filter.mp hA
    have hf := (Finset.mem_sdiff.mp ha).1
    have h2 := (disjoint_triple_count_v50 R hs A hf (by omega)).1
    have hi : (∑ T∈C,trimmedChargeV51 F T A) ≤ ∑ T∈C, (1+3*(if Disjoint A T then 1 else 0)) := by
      apply Finset.sum_le_sum
      intro T _
      unfold trimmedChargeV51
      split_ifs <;> omega
    rw [Finset.sum_add_distrib,←Finset.mul_sum,Finset.sum_boole,Nat.cast_id,
      Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hi
    omega
  have hh := Finset.sum_le_sum hc
  rw [Finset.sum_const,nsmul_eq_mul,Nat.cast_id] at hh
  rw [← Finset.sum_filter_add_sum_filter_not (trimmedResidualV51 F)
    (fun A=>5<A.card) (fun A=>∑ T∈C,trimmedChargeV51 F T A)]
  exact Nat.add_le_add hh hl

theorem ten_weighted_v51 (R : Root F) (hn : (activeGround F).card=10)
    {C : Family α} (hs : C⊆crownTriplesV22 F) :
    73*C.card ≤ 500+C.card*(5*(shortRowsV51 F).card+4*(eightRowsV51 F).card) +
      (heavyRowsV51 F).card*(C.card+6) := by
  let B := trimmedCrownV51 F
  let l := (shortRowsV51 F).card
  let r := (eightRowsV51 F).card
  let H := (heavyRowsV51 F).card
  let Q := ∑ A∈trimmedResidualV51 F, ∑ T∈C,trimmedChargeV51 F T A
  have hup : ∀ A∈B,∀ D∈F,A⊆D → D∈B :=
    fun _ ha _ hd hsub=>trimmed_upward_v51 R hn ha hd hsub
  have hcut : ∀ A∈B, 7≤A.card :=
    fun _ ha=>Nat.le_trans (by decide : 7≤8) (Finset.mem_filter.mp ha).2
  have hf : ∀ x∈activeGround F,freq (F \ B) x ≤ R.k+l-10 := by
    intro x hx
    have := trimmed_freq_v51 R hn hx
    change freq (trimmedResidualV51 F) x ≤ R.k+(shortRowsV51 F).card-10
    omega
  have h := weighted_sum_v51 R hcut hup hs hf 4
  have he : (F \ B).card + 10 = 2*R.k+l := by
    have hc := actual_residual_card_v25 R
    have hsize := trimmed_size_v51 R
    have hF := R.size
    change (trimmedResidualV51 F).card+10 = 2*R.k+(shortRowsV51 F).card
    omega
  have hk := R.kBound
  have hk' := root_k_ge_32_v50 R
  have hq : Q ≤ H*(C.card+6) + C.card*(4*r) := ten_charge_cap_v51 R hn hs
  rw [hn] at h
  change 8*(F \ B).card*C.card + 135*C.card ≤
      (18*(R.k+l-10)+13)*C.card + 1000 + 2*Q at h
  have hv : 146 + (18*(R.k+l-10)+13) ≤ 8*(F \ B).card + 135 + 10*l := by omega
  have hmul := Nat.mul_le_mul_right C.card hv
  rw [Nat.add_mul,Nat.add_mul (8*_+_),Nat.add_mul (8*_)] at hmul
  change 73*C.card ≤ 500+C.card*(5*l+4*r)+H*(C.card+6)
  rw [Nat.mul_add,← Nat.mul_assoc C.card 5,Nat.mul_comm C.card 5,Nat.mul_assoc 5,
      Nat.mul_comm C.card l,←Nat.mul_assoc C.card 4,Nat.mul_comm C.card 4,Nat.mul_assoc 4]
  rw [←Nat.mul_assoc C.card 4,Nat.mul_comm C.card 4,Nat.mul_assoc 4] at hq
  rw [Nat.mul_assoc 10] at hmul
  omega

/-- All normalized roots on ten active points are excluded. -/
theorem root_ten_impossible_v51 (R : Root F) (hn : (activeGround F).card=10) : False := by
  let B := actualCrownV23 F
  obtain ⟨hb,_,hc,h100,hinc⟩ := ten_three_v49 R hn
  let S := 100-crownRankSum B
  have hr : crownRankSum B+S=100 := Nat.add_sub_of_le h100
  have htop : activeGround F ∈ B := Finset.mem_insert_self _ _
  have hcost := high_fee_bound_v49 R hn B hb hc hr htop
  have hq := root_quad_actual_v49 R hn B hb hc hr htop
  obtain ⟨hs,he,hle,ht⟩ := cut_triple_v49 R B hb
  let C := crownTriplesV22 ((F.erase ∅) \ B)
  have hC : C⊆crownTriplesV22 F := by
    intro T hT
    obtain ⟨ha,h3⟩ := Finset.mem_filter.mp hT
    exact Finset.mem_filter.mpr ⟨(Finset.mem_erase.mp (Finset.mem_sdiff.mp ha).1).2,h3⟩
  have hcharge := ten_weighted_v51 R hn hC
  have hbudget := trimmed_shortfall_v51 R hn
  have hH := trimmed_heavy_count_v51 (F:=F)
  have hH' := heavy_rows_cap_v51 (F:=F)
  dsimp only [C,B,S] at *
  exact ten_all_scalar_v51 R.k (crownTriplesV22 ((F.erase ∅) \ actualCrownV23 F)).card
    _ _ _ _ _ _ _ R.kBound (by omega) (by omega) hle (by omega) hq (by omega) hH hH' hcharge

theorem root_ge_eleven_v51 (R : Root F) : 11≤(activeGround F).card := by
  by_contra! h
  have := root_ge_ten_v49 R
  exact root_ten_impossible_v51 R (by omega)

#print axioms ten_weighted_v51
#print axioms root_ten_impossible_v51
#print axioms root_ge_eleven_v51
end Frankl78
