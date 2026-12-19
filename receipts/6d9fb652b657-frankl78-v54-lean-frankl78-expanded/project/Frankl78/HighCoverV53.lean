import Frankl78.HighTangentV53
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 3500000

theorem residual_hi_v53 {A : Finset α} (h : A∈ordinaryResidual F) :
    A.card+2≤(activeGround F).card := by
  obtain ⟨hf,hn⟩ := Finset.mem_sdiff.mp h
  have hs := crown_member_ground hf
  let U := activeGround F
  have hne : A≠U := fun e=>hn (Finset.mem_insert.mpr (Or.inl e))
  obtain ⟨x,hx,hx'⟩ := Finset.not_subset.mp (show ¬U⊆A from fun hw=>hne (Finset.Subset.antisymm hs hw))
  have hev : A⊆U.erase x := fun y hy=>Finset.mem_erase.mpr ⟨fun e=>hx' (e ▸ hy),hs hy⟩
  have hlt : A.card < (U.erase x).card := by
    by_contra! hge
    exact hn (Finset.mem_insert.mpr (Or.inr (Finset.mem_image.mpr
      ⟨x,hx,(Finset.eq_of_subset_of_card_le hev hge).symm⟩)))
  rw [Finset.card_erase_of_mem hx] at hlt
  change A.card+2≤U.card
  omega

theorem high_excess_v53 (hn : 14≤(activeGround F).card) :
    let n := (activeGround F).card
    let G := ordinaryResidual F
    (n-7)*(∑ A∈G,(A.card-6)) ≤ (n-8)*(∑ A∈G,(A.card-5)) := by
  intro n G
  rw [Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro A ha
  have h : A.card+2≤n := residual_hi_v53 ha
  by_cases h6 : 6≤A.card
  · have h1 : n-7=n-8+1 := by unfold n;omega
    have h2 : A.card-5=A.card-6+1 := by omega
    rw [h1,h2,Nat.add_mul,Nat.mul_add,one_mul,mul_one]
    omega
  rw [Nat.sub_eq_zero_of_le (by omega : A.card≤6),mul_zero]
  omega

/-- A six-set has a residual extension covering each outside point.
Counting the ten new points gives an excess of at least ten. -/
theorem high_six_cover_v53 (R : Root F) (hs : R.k≤R.h+4)
    (hk : 37≤R.k) (hn : (activeGround F).card=16)
    {T : Finset α} (ht : T∈ordinaryResidual F) (ht6 : T.card=6) :
    10≤∑ A∈ordinaryResidual F,(A.card-6) := by
  let G := ordinaryResidual F
  let E := ∑ A∈G,(A.card-6)
  by_contra! h
  change E<10 at h
  have hsub : activeGround F \ T ⊆ G.biUnion (fun A=>if T⊆A then A \ T else ∅) := by
    intro x hx
    obtain ⟨hx,hx'⟩ := Finset.mem_sdiff.mp hx
    have hl : 17≤freq G x := by
      have := ordinary_residual_freq R hs hx
      have := R.zLeast x (mem_activeGround.mp hx)
      have hz : R.h=freq F R.z := upper_card F R.z
      unfold G
      omega
    have hlow : ∃ A∈G,x∈A ∧ A.card≤8 := by
      by_contra! hbig
      have hfreq : freq G x≤E := by
        have hsum : (∑ A∈G,(if x∈A then 1 else 0 : ℕ)) ≤ E := by
          apply Finset.sum_le_sum
          intro A ha
          split
          · next h=>have := hbig A ha h;omega
          omega
        rw [Finset.sum_boole,Nat.cast_id] at hsum
        exact hsum
      omega
    obtain ⟨A,ha,hxA,h8⟩ := hlow
    have hu : T∪A∈G := by
      refine Finset.mem_sdiff.mpr ⟨R.minimal.1.1 _ (Finset.mem_sdiff.mp ht).1 _ (Finset.mem_sdiff.mp ha).1,?_⟩
      intro hv
      have := ordinary_member_min_v51 hv
      have := Finset.card_union_le T A
      omega
    refine Finset.mem_biUnion.mpr ⟨T∪A,hu,?_⟩
    rw [if_pos Finset.subset_union_left]
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ hxA,hx'⟩
  have htotal := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have ht' := crown_member_ground (Finset.mem_sdiff.mp ht).1
  have hct := Finset.card_sdiff_add_card_eq_card ht'
  have hcost : (∑ A∈G, (if T⊆A then A \ T else ∅ : Finset α).card)≤E := by
    apply Finset.sum_le_sum
    intro A _
    split
    · next h'=>have := Finset.card_sdiff_add_card_eq_card h';omega
    simp
  have := htotal.trans hcost
  omega

theorem high_six_forced_v53 (R : Root F) (hs : R.k≤R.h+4)
    (hk : 37≤R.k) (hn : (activeGround F).card=16)
    (hN : 57≤((ordinaryResidual F).filter (fun A=>5≤A.card)).card) :
    10≤∑ A∈ordinaryResidual F,(A.card-6) ∨ 12≤((ordinaryResidual F).filter (fun A=>A.card=5)).card := by
  by_cases h : ∃ T∈ordinaryResidual F,T.card=6
  · obtain ⟨T,ht,h6⟩ := h
    exact Or.inl (high_six_cover_v53 R hs hk hn ht h6)
  push_neg at h
  have hl : (∑ A∈ordinaryResidual F,(if 5≤A.card then 1 else 0 : ℕ)) ≤
      (∑ A∈ordinaryResidual F,((A.card-6)+(if A.card=5 then 1 else 0))) := by
    apply Finset.sum_le_sum
    intro A ha
    have := h A ha
    split_ifs <;> omega
  rw [Finset.sum_add_distrib,Finset.sum_boole,Finset.sum_boole,Nat.cast_id,Nat.cast_id] at hl
  omega
#print axioms high_six_forced_v53
#print axioms high_excess_v53
end Frankl78
