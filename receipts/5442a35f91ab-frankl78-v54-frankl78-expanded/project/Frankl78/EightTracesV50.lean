import Frankl78.SixBoundaryV50
namespace Frankl78
variable {α : Type*} [DecidableEq α] {F : Family α}

/-- Two common points cannot imply one another when the frequency span is
at most nine. Separating them in both directions and taking the union gives
three distinct nonempty traces in the lower family. -/
theorem root_three_traces_v50 (R : Root F) (hj : 2≤R.j) (hspan : R.k≤R.h+9) :
    let J := rootCommon F R.z
    let A := lower F R.z
    let Y := A.filter (fun B => (B∩J).Nonempty)
    3 ≤ (Y.image (fun T => T∩J)).card := by
  intro J A Y
  have himp : ∀ i∈J, ProperImpliesV23 F R.z i := by
    intro i hi
    obtain ⟨hne,_,hall⟩ := root_common_mem.mp hi
    refine ⟨hne.symm,fun B hb hz => ?_⟩
    have hu : B.erase R.z ∈ upper F R.z :=
      Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hb,hz⟩,rfl⟩
    exact (Finset.mem_erase.mp (hall _ hu)).2
  have hsep : ∀ x∈J, ∀ y∈J, x≠y → ∃ B∈A, x∈B ∧ y∉B := by
    intro x hx y hy hne
    by_contra! hall
    have hi : ProperImpliesV23 F x y := by
      refine ⟨hne,fun B hb hxb => ?_⟩
      by_cases hz : R.z∈B
      · exact (himp y hy).2 B hb hz
      exact hall B (Finset.mem_filter.mpr ⟨hb,hz⟩) hxb
    have h1 := root_imp_gap_v23 R R.zActive (himp x hx)
    have h2 := root_imp_gap_v23 R (root_common_mem.mp hx).2.1 hi
    have h3 := root_cap R y
    have h4 : R.h = freq F R.z := upper_card F R.z
    omega
  obtain ⟨x,hx,y,hy,hne⟩ := Finset.one_lt_card.mp (show 1 < J.card from hj)
  obtain ⟨B,hB,hxb,hyb⟩ := hsep x hx y hy hne
  obtain ⟨C,hC,hyc,hxc⟩ := hsep y hy x hx hne.symm
  let D := B∪C
  have hD : D∈A := lower_UC R.minimal.1.1 R.z B hB C hC
  have hxb' : x∈B∩J := Finset.mem_inter.mpr ⟨hxb,hx⟩
  have hyc' : y∈C∩J := Finset.mem_inter.mpr ⟨hyc,hy⟩
  have hxd : x∈D∩J := Finset.mem_inter.mpr ⟨Finset.mem_union_left _ hxb,hx⟩
  have hyd : y∈D∩J := Finset.mem_inter.mpr ⟨Finset.mem_union_right _ hyc,hy⟩
  have hbc : B∩J ≠ C∩J := fun e => hxc (Finset.mem_inter.mp (e ▸ hxb')).1
  have hbd : B∩J ≠ D∩J := fun e => hyb (Finset.mem_inter.mp (e.symm ▸ hyd)).1
  have hcd : C∩J ≠ D∩J := fun e => hxc (Finset.mem_inter.mp (e.symm ▸ hxd)).1
  have hs : ({B∩J,C∩J,D∩J} : Family α) ⊆ Y.image (fun T => T∩J) :=
    Finset.insert_subset (Finset.mem_image.mpr ⟨B,Finset.mem_filter.mpr ⟨hB,⟨x,hxb'⟩⟩,rfl⟩)
      (Finset.insert_subset (Finset.mem_image.mpr ⟨C,Finset.mem_filter.mpr ⟨hC,⟨y,hyc'⟩⟩,rfl⟩)
      (Finset.singleton_subset_iff.mpr
        (Finset.mem_image.mpr ⟨D,Finset.mem_filter.mpr ⟨hD,⟨x,hxd⟩⟩,rfl⟩)))
  exact le_trans (by simp [hbc,hbd,hcd]) (Finset.card_le_card hs)

theorem eight_traces_v50 (R : Root F) (hk : R.k=31) (hj : R.j=2 ∨ R.j=3)
    (hh : R.h=22) (_hg : 5≤R.g) (_hg' : R.g≤6) (_ht : R.j+R.g≤10) :
    let J := rootCommon F R.z
    let A := lower F R.z
    let Y := A.filter (fun B => (B∩J).Nonempty)
    3 ≤ (Y.image (fun T => T∩J)).card :=
  root_three_traces_v50 R (by omega) (by omega)

#print axioms root_three_traces_v50
#print axioms eight_traces_v50
end Frankl78
