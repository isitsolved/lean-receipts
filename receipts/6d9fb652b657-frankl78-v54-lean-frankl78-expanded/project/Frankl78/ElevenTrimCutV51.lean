import Frankl78.WeightedFibreV51
import Frankl78.MainV50

/-! On eleven points keep only the rows of size at least nine in the
actual crown. Each row returned to the residual loses at least two units
of crown rank. A source with one outgoing edge costs at least five units,
and the selected source costs at least nine. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 2500000

noncomputable def elevenTrimCrownV51 (F : Family α) : Family α :=
  (actualCrownV23 F).filter (fun A=>9≤A.card)

noncomputable def elevenTrimResidualV51 (F : Family α) : Family α := F \ elevenTrimCrownV51 F

noncomputable def elevenShortRowsV51 (F : Family α) : Family α := actualCrownV23 F \ elevenTrimCrownV51 F

noncomputable def elevenNineRowsV51 (F : Family α) : Family α :=
  (actualCrownV23 F).filter (fun A=>A.card=9)

noncomputable def elevenTrimChargeV51 (F : Family α) (T A : Finset α) : ℕ :=
  if A∪T ∈ elevenTrimCrownV51 F then (if Disjoint A T then 4 else 1) else 0

theorem elevenTrim_upward_v51 (R : Root F) (hn : (activeGround F).card=11)
    {A B : Finset α} (ha : A∈elevenTrimCrownV51 F) (hb : B∈F) (hsub : A⊆B) :
    B∈elevenTrimCrownV51 F := by
  have h8 := (Finset.mem_filter.mp ha).2
  have hcard := Finset.card_le_card hsub
  by_cases hc : B∈actualCrownV23 F
  · exact Finset.mem_filter.mpr ⟨hc,by omega⟩
  have hB := actual_residual_rank_v50 R (Finset.mem_sdiff.mpr ⟨hb,hc⟩)
  have he : A=B := Finset.eq_of_subset_of_card_le hsub (by omega)
  exact he ▸ ha

theorem elevenTrim_size_v51 (R : Root F) :
    (elevenTrimResidualV51 F).card = (actualResidualV25 F).card + (elevenShortRowsV51 F).card := by
  have ht : elevenTrimCrownV51 F ⊆ actualCrownV23 F := Finset.filter_subset _ _
  have h := Finset.card_sdiff_add_card_eq_card ht
  have hc := Finset.card_sdiff_add_card_eq_card (root_actual_crown_subset_v23 R)
  have he := Finset.card_sdiff_add_card_eq_card (Finset.Subset.trans ht (root_actual_crown_subset_v23 R))
  unfold elevenTrimResidualV51 actualResidualV25 elevenShortRowsV51
  omega

theorem elevenTrim_freq_v51 (R : Root F) (hn : (activeGround F).card=11)
    {x : α} (hx : x∈activeGround F) :
    freq (elevenTrimResidualV51 F) x + 11 ≤ R.k + (elevenShortRowsV51 F).card := by
  have ht : elevenTrimCrownV51 F ⊆ actualCrownV23 F := Finset.filter_subset _ _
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
  have hu : freq (elevenShortRowsV51 F) x ≤ (elevenShortRowsV51 F).card := Finset.card_filter_le _ _
  unfold elevenTrimResidualV51 elevenShortRowsV51 at *
  omega

theorem elevenTrim_shortfall_v51 (R : Root F) (hn : (activeGround F).card=11) :
    2*(elevenShortRowsV51 F).card + (elevenNineRowsV51 F).card + crownRankSum (actualCrownV23 F) ≤ 121 := by
  let B := actualCrownV23 F
  let U := activeGround F
  have ht : U∈B := Finset.mem_insert_self _ _
  have hU : U.card=11 := hn
  have hc : B.card=12 := (root_actual_crown_card_v23 R).trans (by omega)
  have hshort : B.filter (fun A=>A.card<9) = elevenShortRowsV51 F := by
    ext A
    simp only [B,elevenShortRowsV51,elevenTrimCrownV51,Finset.mem_filter,Finset.mem_sdiff,not_and]
    constructor
    · exact fun h => ⟨h.1,fun _ => not_le.mpr h.2⟩
    · exact fun h => ⟨h.1,lt_of_not_ge (h.2 h.1)⟩
  have hsum : (∑ A∈B, (2*(if A.card<9 then 1 else 0) +
      (if A.card=9 then 1 else 0) + A.card)) ≤ ∑ A∈B,(10+(if U=A then 1 else 0 : ℕ)) := by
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

theorem elevenTrim_light_v51 {T : Finset α} (ht : T.card=3) :
    let L := (elevenTrimResidualV51 F).filter (fun A=>¬6<A.card)
    (∑ A∈L,elevenTrimChargeV51 F T A) ≤ 4*(elevenNineRowsV51 F).card := by
  let L := (elevenTrimResidualV51 F).filter (fun A=>¬6<A.card)
  let D := L.filter (fun A=>A∪T∈elevenTrimCrownV51 F)
  have hd : ∀ A∈D, A∪T∈elevenNineRowsV51 F ∧ Disjoint A T := by
    intro A hA
    obtain ⟨ha,hc⟩ := Finset.mem_filter.mp hA
    have hl := (Finset.mem_filter.mp ha).2
    obtain ⟨hb,h8⟩ := Finset.mem_filter.mp hc
    have hu := Finset.card_union_add_card_inter A T
    exact ⟨Finset.mem_filter.mpr ⟨hb,by omega⟩,Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.card_eq_zero.mp (by omega))⟩
  have hcnt : D.card ≤ (elevenNineRowsV51 F).card := by
    apply Finset.card_le_card_of_injOn (fun A=>A∪T) (fun A hA=>(hd A hA).1)
    intro A ha B hb he
    change A∪T=B∪T at he
    ext x
    constructor
    · intro hx
      have hh : x∈B∪T := he ▸ Finset.mem_union_left T hx
      exact (Finset.mem_union.mp hh).resolve_right (Finset.disjoint_left.mp (hd A ha).2 hx)
    · intro hx
      have hh : x∈A∪T := he.symm ▸ Finset.mem_union_left T hx
      exact (Finset.mem_union.mp hh).resolve_right (Finset.disjoint_left.mp (hd B hb).2 hx)
  have hi : (∑ A∈L,elevenTrimChargeV51 F T A) ≤
      ∑ A∈L, 4*(if A∪T ∈ elevenTrimCrownV51 F then 1 else 0) := by
    apply Finset.sum_le_sum
    intro A _
    unfold elevenTrimChargeV51
    split_ifs <;> omega
  rw [←Finset.mul_sum,Finset.sum_boole,Nat.cast_id] at hi
  exact hi.trans (Nat.mul_le_mul_left 4 hcnt)

theorem elevenTrim_loss_v51 (R : Root F) (hn : (activeGround F).card=11)
    (hk : R.k=36) (hh : R.h≤27) (hj : R.j=1)
    (hsucc : ∀ p, Active F p → (impSuccV23 F p).card≤1) :
    5*121+4+crownRankSum F ≤ 396+5*crownRankSum (actualCrownV23 F) ∧
      crownRankSum (actualCrownV23 F)+1≤121 := by
  let U := activeGround F
  have hz : R.z∈U := mem_activeGround.mpr R.zActive
  have hz1 : (impSuccV23 F R.z).card=1 := by rw [source_common_eq_v23 R.zActive]; exact hj
  have hlocal : ∀ p∈U, 5*(impSuccV23 F p).card + freq F p +
      (if R.z=p then 4 else 0) ≤ R.k := by
    intro p hp
    have ha := mem_activeGround.mp hp
    have h1 := hsucc p ha
    by_cases h : R.z=p
    · subst p
      have hh' : R.h=freq F R.z := upper_card F R.z
      rw [if_pos rfl]; omega
    rw [if_neg h]
    by_cases he : (impSuccV23 F p).Nonempty
    · obtain ⟨v,hv⟩ := he
      have hgap := root_imp_gap_v23 R ha (mem_impSucc_v23.mp hv).2
      have := root_cap R v
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp he,Finset.card_empty]
      simpa using root_cap R p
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
  rw [show U.card=11 from hn,hk] at h
  rw [show U.card=11 from hn] at hd
  omega

#print axioms elevenTrim_loss_v51
end Frankl78
