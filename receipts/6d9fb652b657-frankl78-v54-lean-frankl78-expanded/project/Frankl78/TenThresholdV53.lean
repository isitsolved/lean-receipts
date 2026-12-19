import Frankl78.MainV50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}
set_option maxHeartbeats 1500000

theorem ten_threshold_v53 (R : Root F) (C : RootUpperData R) {Z : Family α} {M : Finset α}
    (hz : Z⊆lower F R.z) (hm : ∀ B∈Z,B⊆M) (_hMV : M ⊆ rootVarying F R.z)
    (hZ : 33≤Z.card) (hd : R.d=10) (hk : 37≤R.k ∧ R.k≤38) (hh : 28≤R.h ∧ R.h≤29) :
    ∀ q∈rootVarying F R.z, 5≤(C.Q q∩M).card := by
  intro q hq
  have ha := cut_absorbs R.minimal.1.1 R.z
  obtain ⟨x,hx,δ,hδ,hmax,h2,_⟩ := root_residual_offsets R (s:=R.h-20) (by omega) (by omega) (by omega)
  have hcap := hmax q hq
  have hx := Finset.card_le_card (Finset.filter_subset_filter (fun A=>q∈A) hz)
  change (Z.filter (fun A=>q∈A)).card ≤ freq (lower F R.z) q at hx
  have hsum := Finset.card_filter_add_card_filter_not (s:=Z) (fun A=>q∈A)
  let D := C.Q q∩M
  by_contra! h
  have hd' : D.card≤4 := by unfold D; omega
  have ht := tiny_triples_v50 R D hd'
  have hb : Z.filter (fun A=>q∉A) ⊆ insert ∅ (insert D ((crownTriplesV22 F).filter (fun A=>A⊆D))) := by
    intro A hA
    obtain ⟨hA,hqA⟩ := Finset.mem_filter.mp hA
    have hf := (Finset.mem_filter.mp (hz hA)).1
    obtain ⟨hQ,hQq,hmx⟩ := C.threshold q hq
    have hsub : A⊆D := by
      refine Finset.subset_inter ?_ (hm A hA)
      exact Finset.Subset.trans (show A⊆A∪C.Q q from Finset.subset_union_left)
        (hmx _ (ha A (hz hA) _ hQ) (by simp [hqA,hQq]))
    by_cases h0 : A=∅
    · exact Finset.mem_insert.mpr (Or.inl h0)
    have h3 := root_nonempty_rank_three R hf h0
    by_cases h4 : D.card≤A.card
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr
        (Or.inl (Finset.eq_of_subset_of_card_le hsub h4))))
    exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hf,by omega⟩,hsub⟩))))
  have := (Finset.card_le_card hb).trans (Finset.card_insert_le _ _)
  have := Finset.card_insert_le D ((crownTriplesV22 F).filter (fun A=>A⊆D))
  omega
#print axioms ten_threshold_v53
end Frankl78
