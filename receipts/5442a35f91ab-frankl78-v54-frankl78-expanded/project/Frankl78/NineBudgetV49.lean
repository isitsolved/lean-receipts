import Frankl78.EightBudgetV48
import Frankl78.MatchingProjection
import Frankl78.FourTraceBridge

/-! Each source with at most four out-neighbours pays at least three
frequency units per outgoing edge. This applies to every source on nine
points. The global span-eight matching bound increases the price to five. -/
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- The slack two and four arguments apply at any active cut. -/
theorem source_cost_three_v49 (R : Root F) {z : α} (hz : Active F z)
    (hj : 2 ≤ (rootCommon F z).card) (hj4 : (rootCommon F z).card ≤ 4) :
    freq F z + 3*(rootCommon F z).card ≤ R.k := by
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
  have hJ : 2 ≤ J.card := hj
  have hJ4 : J.card ≤ 4 := hj4
  change ¬freq F z + 3*J.card ≤ R.k at hn
  have hD : lower F z ∩ upper F z ⊆ fullTrace (lower F z) J := by
    intro B hB
    obtain ⟨hBA,hBH⟩ := Finset.mem_inter.mp hB
    exact Finset.mem_filter.mpr ⟨hBA,fun q hq => (hc q hq).2 B hBH⟩
  have h5 := le_trans (root_pairs R z hz) (Finset.card_le_card hD)
  have hbudget : ∀ q∈J, freq (properUnselected A J Q) q≤3 ∧
      (J.card≤3 → freq (properUnselected A J Q) q≤1) := by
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
    have hcap := (hbudget p hp).1
    simp only [Finset.card_singleton,mul_one] at h
    dsimp only [A] at hcap; omega
  by_cases h3 : J.card ≤ 3
  · obtain ⟨p,hp⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
    have hcard := Finset.card_erase_add_one hp
    obtain ⟨q,hq⟩ := Finset.card_pos.mp (show 0 < (J.erase p).card by omega)
    have hq' := Finset.mem_erase.mp hq
    have hL := oneSide_width hQ ha hp hq'.2 1 ((hbudget p hp).2 h3)
    have hR := oneSide_width hQ ha hq'.2 hp 1 ((hbudget q hq'.2).2 h3)
    have hpair := pair_side_count (A := A) (Ne.symm hq'.1)
    have hp' := hpairs p hp
    dsimp only [A] at hpair hp'
    omega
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
    have hb := (hbudget i (hIJ hi)).1
    dsimp only [A] at hb; omega
  · exact fun i hi=>hpairs i (hIJ hi)


theorem nine_local_budget_v49 (R : Root F) (hn : (activeGround F).card=9)
    {p : α} (hp : p∈activeGround F) :
    3*(impSuccV23 F p).card + freq F p ≤ R.k ∧
    (R.k≤R.h+8 → 5*(impSuccV23 F p).card + freq F p ≤ R.k) := by
  have ha := mem_activeGround.mp hp
  have hspan := fun (hs : R.k≤R.h+8) => (root_matching_v24 R hs).2.1 p ha
  rw [source_common_eq_v23 ha] at hspan ⊢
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
    by_cases h2 : 2≤(rootCommon F p).card
    · have hs := source_cost_three_v49 R ha h2 (by omega)
      exact ⟨by omega,fun h => by have := hspan h; omega⟩
    · omega
  · omega

/-- Cut out the top and all the coatoms present in the family.
The cost of each absent coatom is paid by at least one source. -/
theorem nine_budget_v49 (R : Root F) (hn : (activeGround F).card=9) :
    ∃ (m : ℕ) (B : Family α), m ≤ 9 ∧ B ⊆ F.erase ∅ ∧ (∀ A∈B,8≤A.card) ∧
      B.card+m=10 ∧ crownRankSum B+8*m=81 ∧
      3*m + crownRankSum F ≤ 9*R.k ∧ (R.k≤R.h+8 → 5*m + crownRankSum F ≤ 9*R.k) := by
  classical
  let U := activeGround F
  let M := U.biUnion (impSuccV23 F)
  let W := U \ M
  let S := W.image (fun x => U.erase x)
  let B := insert U S
  have hU : U.card=9 := hn
  have hm : M ⊆ U := by
    intro y hy
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hy
    exact (mem_impSucc_v23.mp hp).1
  have hwm : W.card+M.card=9 := (Finset.card_sdiff_add_card_eq_card hm).trans hU
  have hw : W ⊆ U := Finset.sdiff_subset
  have hS : S ⊆ F := by
    intro A hA
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨T,hT⟩ := exists_threshold R.minimal.1.1 y ⟨∅,R.emptyMember,by simp⟩
    have he : T=U.erase y := by
      apply Finset.Subset.antisymm
      · intro x hx
        exact Finset.mem_erase.mpr ⟨fun e => hT.2.1 (e ▸ hx),crown_member_ground hT.1 hx⟩
      · intro x hx
        by_contra h
        obtain ⟨hne,hxU⟩ := Finset.mem_erase.mp hx
        apply (Finset.mem_sdiff.mp hy).2
        apply Finset.mem_biUnion.mpr
        refine ⟨x,hxU,mem_impSucc_v23.mpr ⟨hw hy,hne,?_⟩⟩
        intro A hA hxA
        by_contra hyA
        exact h (hT.2.2 A hA hyA hxA)
    exact he ▸ hT.1
  have hr : ∀ A∈S,A.card=8 := by
    intro A hA
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hA
    have hh := Finset.card_erase_add_one (hw hy)
    omega
  have ht : U∉S := fun h => by have hh := hr U h; omega
  have h7 : ∀ A∈B,8≤A.card := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl|h
    · omega
    · exact (hr A h).ge
  have hb : B ⊆ F.erase ∅ := by
    intro A hA
    refine Finset.mem_erase.mpr ⟨Finset.nonempty_iff_ne_empty.mp
      (Finset.card_pos.mp (by have := h7 A hA; omega)),?_⟩
    rcases Finset.mem_insert.mp hA with rfl|h
    · exact root_top_v48 R
    · exact hS h
  have hsc : S.card=W.card := Finset.card_image_of_injOn
    (fun _ ha _ hb e => crown_erase_injective U (hw ha) (hw hb) e)
  have hbc : B.card=S.card+1 := Finset.card_insert_of_not_mem ht
  have hbr : crownRankSum B=9+S.card*8 := by
    unfold crownRankSum B
    rw [Finset.sum_insert ht,hU,Finset.sum_congr rfl hr]
    simp
  have hmc : M.card ≤ ∑ x∈U,(impSuccV23 F x).card := Finset.card_biUnion_le
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx => crown_member_ground hx)
  refine ⟨M.card,B,by omega,hb,h7,by omega,by omega,?_,?_⟩
  · have h := Finset.sum_le_sum (s:=U) (fun x hx => (nine_local_budget_v49 R hn hx).1)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←hf,Finset.sum_const,hU,nsmul_eq_mul,Nat.cast_id] at h
    omega
  · intro hs
    have h := Finset.sum_le_sum (s:=U) (fun x hx => (nine_local_budget_v49 R hn hx).2 hs)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←hf,Finset.sum_const,hU,nsmul_eq_mul,Nat.cast_id] at h
    omega

#print axioms source_cost_three_v49
#print axioms nine_budget_v49
end Frankl78
