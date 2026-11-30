import CubeLayers
import CubeCounting

namespace CubeGrid

/-- If all outer corners are covered by unit cubes, they require every grid point. -/
theorem outer_forces_grid (A : Finset (Point 4)) (hA : A ⊆ box 4 3)
    (ho : vertices 4 3 (origin 4) ⊆ expansion 4 A) : box 4 4 ⊆ expansion 4 A := by
  intro x hx
  have hout := ho (outer_contains 4 x)
  obtain ⟨a, ha, hav⟩ := Finset.mem_biUnion.mp hout
  exact Finset.mem_biUnion.mpr ⟨a,ha,unit_near_outer 4 hx (hA ha) hav⟩

theorem unit_bound (S : Finset (Point 4)) (hS : S.card ≤ 81) : (anchors S 1).card ≤ 16 := by
  by_contra! h
  obtain ⟨A,hs,hc⟩ := Finset.exists_subset_card_eq (s := anchors S 1) (n := 17) h
  have hg : A ⊆ box 4 3 := hs.trans (Finset.filter_subset _ _)
  have v := profile_bound 4 (by decide) A hg (by omega)
  rw [hc] at v
  change 89 ≤ _ at v
  have hu := Finset.card_le_card (expansion_inside S A hs)
  omega

theorem unit_bound_outer (S : Finset (Point 4)) (hS : S.card ≤ 81)
    (h3 : 0 < (anchors S 3).card) : (anchors S 1).card ≤ 15 := by
  by_contra! h
  obtain ⟨A,hs,hc⟩ := Finset.exists_subset_card_eq (s := anchors S 1) (n := 16) h
  have hg : A ⊆ box 4 3 := hs.trans (Finset.filter_subset _ _)
  have v := profile_bound 4 (by decide) A hg (by omega)
  rw [hc] at v
  change 81 ≤ _ at v
  have eu : expansion 4 A = S :=
    Finset.eq_of_subset_of_card_le (expansion_inside S A hs) (by omega)
  obtain ⟨a,ha⟩ := Finset.card_pos.mp h3
  obtain ⟨ga,outer⟩ := Finset.mem_filter.mp ha
  have one : box 4 (4-3) = {origin 4} := by decide +kernel
  rw [one, Finset.mem_singleton] at ga
  subst a
  rw [← eu] at outer
  have huge := Finset.card_le_card (outer_forces_grid A hg outer)
  rw [box_card,eu] at huge
  omega

/-- At most 17 positive axis-parallel vertex cubes on any at-most-81-point
host in the four-dimensional grid of side four. The enumerated anchor domains
give precisely the positive integral side lengths and placements in the grid. -/
theorem at_most_seventeen (S : Finset (Point 4)) (hS : S.card ≤ 81) : cubeCount S ≤ 17 := by
  have a := unit_bound S hS
  have b := full_count_le S hS
  have c : (anchors S 3).card ≤ 1 := by
    have v : (anchors S 3).card ≤ (box 4 (4-3)).card := Finset.card_le_card (Finset.filter_subset _ _)
    simpa [box_card] using v
  unfold cubeCount
  by_cases h13 : 13 ≤ (anchors S 1).card
  · have hb := packing_if_thirteen S hS h13
    by_cases ho : 0 < (anchors S 3).card
    · have := unit_bound_outer S hS ho; omega
    · omega
  · by_cases hu : 0 < (anchors S 1).card
    · have := packing_if_units S hS hu; omega
    · omega

set_option maxHeartbeats 0 in
theorem sharp_grid : (box 4 3).card = 81 ∧ cubeCount (box 4 3) = 17 :=
  ⟨by rw [box_card]; decide, by decide +kernel⟩

theorem exact_maximum :
    (∀ S : Finset (Point 4), S ⊆ box 4 4 → S.card = 81 → cubeCount S ≤ 17) ∧
    ∃ S : Finset (Point 4), S ⊆ box 4 4 ∧ S.card = 81 ∧ cubeCount S = 17 := by
  exact ⟨fun S _ hc => at_most_seventeen S hc.le,
    box 4 3, by decide +kernel, sharp_grid⟩

#print axioms exact_maximum
#print axioms at_most_seventeen
#print axioms profile_bound
end CubeGrid
