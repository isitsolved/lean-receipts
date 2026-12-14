import Frankl78.MatchingSource
import Frankl78.SmallGroundV48

namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- Each nontrivial source spends at least four units beyond its outdegree. -/
theorem source_cost_v48 (R : Root F) {p : α} (hp : Active F p)
    (hj : 1≤(rootCommon F p).card) :
    freq F p+(rootCommon F p).card+4≤R.k := by
  classical
  let J := rootCommon F p
  let G := fullTrace (lower F p) J
  obtain ⟨Q,hQ⟩ := exists_common_thresholds R.minimal.1.1 R.emptyMember p J
  have hc : ∀ i∈J,i≠p ∧ ∀ T∈upper F p,i∈T := fun i hi =>
    ⟨(root_common_mem.mp hi).1,(root_common_mem.mp hi).2.2⟩
  obtain ⟨i,hi⟩ := Finset.card_pos.mp hj
  have hb := actual_common_trace_budget R.minimal.1 R.supportMinimal hp R.k R.size J hc Q hQ hi
  have hD : lower F p∩upper F p⊆G := by
    intro B hB
    obtain ⟨hBA,hBH⟩ := Finset.mem_inter.mp hB
    exact Finset.mem_filter.mpr ⟨hBA,fun q hq=>(hc q hq).2 B hBH⟩
  have h5 := le_trans (root_pairs R p hp) (Finset.card_le_card hD)
  rw [upper_card] at hb
  dsimp only [G,J] at *
  omega

theorem eight_local_budget_v48 (R : Root F) (hn : (activeGround F).card=8)
    {p : α} (hp : p∈activeGround F) :
    3*freq F p+7*(impSuccV23 F p).card ≤ 3*R.k ∧
    (25≤R.k → freq F p+3*(impSuccV23 F p).card ≤ R.k) := by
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
    by_cases he : (rootVarying F p).card=4
    · rw [he] at hpow
      change freq F p ≤ 16 at hpow
      omega
    · omega
  · omega

/-- Cut out the top and all the coatoms present in the family.
The cost of each absent coatom is paid by at least one source. -/
theorem eight_budget_v48 (R : Root F) (hn : (activeGround F).card=8) :
    ∃ (m : ℕ) (B : Family α), m ≤ 8 ∧ B ⊆ F.erase ∅ ∧ (∀ A∈B,7≤A.card) ∧
      B.card+m=9 ∧ crownRankSum B+7*m=64 ∧
      3*crownRankSum F+7*m ≤ 24*R.k ∧ (25≤R.k → crownRankSum F+3*m ≤ 8*R.k) := by
  classical
  let U := activeGround F
  let M := U.biUnion (impSuccV23 F)
  let W := U \ M
  let S := W.image (fun x => U.erase x)
  let B := insert U S
  have hU : U.card=8 := hn
  have hm : M ⊆ U := by
    intro y hy
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hy
    exact (mem_impSucc_v23.mp hp).1
  have hwm : W.card+M.card=8 := (Finset.card_sdiff_add_card_eq_card hm).trans hU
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
  have hr : ∀ A∈S,A.card=7 := by
    intro A hA
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hA
    have hh := Finset.card_erase_add_one (hw hy)
    omega
  have ht : U∉S := fun h => by have hh := hr U h; omega
  have h7 : ∀ A∈B,7≤A.card := by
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
  have hbr : crownRankSum B=8+S.card*7 := by
    unfold crownRankSum B
    rw [Finset.sum_insert ht,hU,Finset.sum_congr rfl hr]
    simp
  have hmc : M.card ≤ ∑ x∈U,(impSuccV23 F x).card := Finset.card_biUnion_le
  have hf : crownRankSum F=∑ x∈U,freq F x :=
    crown_incidence_identity (fun _ hx => crown_member_ground hx)
  refine ⟨M.card,B,by omega,hb,h7,by omega,by omega,?_,?_⟩
  · have h := Finset.sum_le_sum (s:=U) (fun x hx => (eight_local_budget_v48 R hn hx).1)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.mul_sum,←hf,Finset.sum_const,hU,
      nsmul_eq_mul,Nat.cast_id] at h
    omega
  · intro hk
    have h := Finset.sum_le_sum (s:=U) (fun x hx => (eight_local_budget_v48 R hn hx).2 hk)
    rw [Finset.sum_add_distrib,←Finset.mul_sum,←hf,Finset.sum_const,hU,nsmul_eq_mul,Nat.cast_id] at h
    omega

#print axioms eight_budget_v48
end Frankl78
