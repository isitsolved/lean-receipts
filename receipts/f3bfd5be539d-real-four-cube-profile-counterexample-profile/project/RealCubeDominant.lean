import RealCubeIncidence
import RealCubeExpansion

namespace RealCube
noncomputable section
open scoped Classical

private theorem budget_small : ∀ t : Fin 7,
    6 * (4*(t:ℕ)*t + 12*t + 8*edgeMax t + t*(18-t)) ≤ 344*t := by decide +kernel

theorem group_budget {C : Finset Cube} {S : Finset (Point 4)} (sup : supported S C)
    (hC : C.card = 18) {h : ℝ} (hh : 0<h) (hs : (sideGroup C h).card ≤ 6) :
    6*pairs (sideGroup C h) C overlap ≤ 344*(sideGroup C h).card := by
  let G := sideGroup C h
  let D := C \ G
  have sg : G ⊆ C := Finset.filter_subset _ _
  have dc : D.card = 18-G.card := by rw [Finset.card_sdiff_of_subset sg,hC]
  have rest (c) (hc : c ∈ G) (e) (he : e ∈ D) : overlap c e ≤ 1 := by
    obtain ⟨ec,eg⟩ := Finset.mem_sdiff.mp he
    have cside : c.2 = h := (Finset.mem_filter.mp hc).2
    have distinct : c.2 ≠ e.2 := by
      intro eq
      exact eg (Finset.mem_filter.mpr ⟨ec,eq.symm.trans cside⟩)
    exact unequal_inter_card 4 (sup c (sg hc)).1 (sup e ec).1 distinct c.1 e.1
  have across : pairs G D overlap ≤ G.card*D.card := by
    calc
      _ ≤ ∑ _c ∈ G,∑ _e ∈ D,1 := Finset.sum_le_sum (fun c hc => Finset.sum_le_sum (rest c hc))
      _ = _ := by simp
  have u : G ∪ D = C := Finset.union_sdiff_of_subset sg
  have disj : Disjoint G D := Finset.disjoint_sdiff
  have rowEq : pairs G C overlap = pairs G G overlap + pairs G D overlap := by
    conv_lhs => rw [← u]
    simp only [pairs,Finset.sum_union disj,Finset.sum_add_distrib]
  have inside := small_weight_sum h hh (bases C h) (by rw [bases_card]; exact hs)
  rw [← pairs_of_bases, bases_card] at inside
  have numeric := budget_small ⟨G.card,by change (sideGroup C h).card < 7; omega⟩
  change 6*(4*G.card*G.card+12*G.card+8*edgeMax G.card+G.card*(18-G.card)) ≤ 344*G.card at numeric
  change pairs G G overlap ≤ 4*G.card*G.card+12*G.card+8*edgeMax G.card at inside
  rw [dc] at across
  change 6 * pairs G C overlap ≤ 344*G.card
  rw [rowEq]
  omega

/-- A hypothetical family of eighteen positive cubes supported on at most
eighty-one real points has at least seven cubes of a single side length. -/
theorem dominant_side {C : Finset Cube} {S : Finset (Point 4)} (sup : supported S C)
    (hC : C.card = 18) (hS : S.card ≤ 81) :
    ∃ h ∈ C.image Prod.snd, 7 ≤ (sideGroup C h).card := by
  by_contra! neg
  let H := C.image Prod.snd
  have maps : ∀ c ∈ C,c.2 ∈ H := fun c hc => Finset.mem_image_of_mem _ hc
  have hits (h) (hm : h∈H) : 0<h := by
    obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hm
    exact (sup c hc).1
  have addrows : ∑ h ∈ H,pairs (sideGroup C h) C overlap = pairs C C overlap :=
    Finset.sum_fiberwise_of_maps_to maps (fun c => ∑ e∈C,overlap c e)
  have counts : ∑ h ∈ H,(sideGroup C h).card = 18 :=
    (Finset.card_eq_sum_card_fiberwise (f := Prod.snd) maps).symm.trans hC
  have tot := Finset.sum_le_sum (s:=H) (fun h hm => group_budget sup hC (hits h hm) (by have := neg h hm; omega))
  rw [← Finset.mul_sum,← Finset.mul_sum,addrows,counts] at tot
  have low := incidence_lower S C hS hC sup
  omega

theorem anchor_expansion_inside {C : Finset Cube} {S : Finset (Point 4)} (sup : supported S C) (h : ℝ) :
    expansion 4 h (bases C h) ⊆ S := by
  intro p hp
  obtain ⟨a,ha,va⟩ := Finset.mem_biUnion.mp hp
  obtain ⟨c,hc,eq⟩ := Finset.mem_image.mp ha
  obtain ⟨hc,he⟩ := Finset.mem_filter.mp hc
  apply (sup c hc).2
  simpa only [he,eq] using va

theorem at_most_sixteen_same_side {C : Finset Cube} {S : Finset (Point 4)} (sup : supported S C)
    (hS : S.card ≤ 81) {h : ℝ} (hh : 0<h) : (sideGroup C h).card ≤ 16 := by
  by_contra! contra
  obtain ⟨A,hA,card⟩ := Finset.exists_subset_card_eq (s:=bases C h) (n:=17) (by rw [bases_card];omega)
  have ex := fixed_scale_bound 4 (by decide) hh A (by omega)
  rw [card] at ex
  change 89 ≤ _ at ex
  have sub : expansion 4 h A ⊆ expansion 4 h (bases C h) := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_biUnion.mpr ⟨a,hA ha,hx⟩
  have bound := Finset.card_le_card (sub.trans (anchor_expansion_inside sup h))
  omega

#print axioms dominant_side
#print axioms at_most_sixteen_same_side

end
end RealCube
