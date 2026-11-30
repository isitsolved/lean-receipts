import HuberCommon
import HuberTrapezoid
import HuberContainment
import HuberUnion

namespace HuberDisk
open Set MeasureTheory Huber Finset

noncomputable def cell (h : ℤ) (s : Strip) : Set Plane :=
  closedTrapezoid s.a s.b (h-s.u) (h-s.v) s.u s.v

private theorem strip_data : (∀ i : Fin 10, (centerStrip i).a < (centerStrip i).b ∧
    0 ≤ 2*(centerStrip i).u ∧ 0 ≤ 2*(centerStrip i).v) ∧
    (∀ i : Fin 7, (shiftedStrip i).a < (shiftedStrip i).b ∧
    1 ≤ 2*(shiftedStrip i).u ∧ 1 ≤ 2*(shiftedStrip i).v) := by decide +kernel

private theorem strip_order : (∀ i j : Fin 10, i < j → (centerStrip i).b ≤ (centerStrip j).a) ∧
    (∀ i j : Fin 7, i < j → (shiftedStrip i).b ≤ (shiftedStrip j).a) := by decide +kernel

private theorem choose_center_strip {x : ℝ} (ha : -8 ≤ x) (hb : x ≤ 8) :
    ∃ i : Fin 10, ((centerStrip i).a : ℝ) ≤ x ∧ x ≤ (centerStrip i).b := by
  by_cases h0 : x ≤ (-7 : ℝ)
  · refine ⟨0, ?_, ?_⟩
    · change ((-8:ℤ):ℝ) ≤ x
      norm_num; linarith
    · change x ≤ ((-7:ℤ):ℝ)
      norm_num; linarith
  by_cases h1 : x ≤ (-6 : ℝ)
  · refine ⟨1, ?_, ?_⟩
    · change ((-7:ℤ):ℝ) ≤ x
      norm_num; linarith
    · change x ≤ ((-6:ℤ):ℝ)
      norm_num; linarith
  by_cases h2 : x ≤ (-5 : ℝ)
  · refine ⟨2, ?_, ?_⟩
    · change ((-6:ℤ):ℝ) ≤ x
      norm_num; linarith
    · change x ≤ ((-5:ℤ):ℝ)
      norm_num; linarith
  by_cases h3 : x ≤ (-3 : ℝ)
  · refine ⟨3, ?_, ?_⟩
    · change ((-5:ℤ):ℝ) ≤ x
      norm_num; linarith
    · change x ≤ ((-3:ℤ):ℝ)
      norm_num; linarith
  by_cases h4 : x ≤ (0 : ℝ)
  · refine ⟨4, ?_, ?_⟩
    · change ((-3:ℤ):ℝ) ≤ x
      norm_num; linarith
    · change x ≤ ((0:ℤ):ℝ)
      norm_num; linarith
  by_cases h5 : x ≤ (3 : ℝ)
  · refine ⟨5, ?_, ?_⟩
    · change ((0:ℤ):ℝ) ≤ x
      norm_num; linarith
    · change x ≤ ((3:ℤ):ℝ)
      norm_num; linarith
  by_cases h6 : x ≤ (5 : ℝ)
  · refine ⟨6, ?_, ?_⟩
    · change ((3:ℤ):ℝ) ≤ x
      norm_num; linarith
    · change x ≤ ((5:ℤ):ℝ)
      norm_num; linarith
  by_cases h7 : x ≤ (6 : ℝ)
  · refine ⟨7, ?_, ?_⟩
    · change ((5:ℤ):ℝ) ≤ x
      norm_num; linarith
    · change x ≤ ((6:ℤ):ℝ)
      norm_num; linarith
  by_cases h8 : x ≤ (7 : ℝ)
  · refine ⟨8, ?_, ?_⟩
    · change ((6:ℤ):ℝ) ≤ x
      norm_num; linarith
    · change x ≤ ((7:ℤ):ℝ)
      norm_num; linarith
  refine ⟨9, ?_, ?_⟩
  · change ((7:ℤ):ℝ) ≤ x
    norm_num; linarith
  · change x ≤ ((8:ℤ):ℝ)
    norm_num; linarith

theorem centered_subset :
    convexHull ℝ (latticeDisk (0,0) 8) ⊆ ⋃ i : Fin 10, cell 0 (centerStrip i) := by
  intro p hp
  obtain ⟨hl,hr,lines⟩ := hull_envelope hp
  obtain ⟨i,hlo,hhi⟩ := choose_center_strip hl hr
  apply mem_iUnion.mpr
  refine ⟨i, ⟨⟨hlo,hhi⟩, ?_, ?_⟩⟩
  · apply (div_le_iff₀ (sub_pos.mpr (by exact_mod_cast (strip_data.1 i).1))).mpr
    have hh := (lines i).2
    push_cast
    nlinarith only [hh]
  · apply (le_div_iff₀ (sub_pos.mpr (by exact_mod_cast (strip_data.1 i).1))).mpr
    have hh := (lines i).1
    linarith only [hh]

theorem shifted_superset :
    (⋃ i : Fin 7, cell 1 (shiftedStrip i)) ⊆ convexHull ℝ (latticeDisk (1/2,1/2) 8) := by
  apply iUnion_subset
  intro i
  apply closedTrapezoid_subset_hull (by exact_mod_cast (strip_data.2 i).1)
  · simpa using corners_mem i true false
  · simpa using corners_mem i false false
  · simpa using corners_mem i true true
  · simpa using corners_mem i false true

private theorem cell_volume (h : ℤ) (s : Strip) (hab : s.a < s.b) (h₀ : h ≤ 2*s.u)
    (h₁ : h ≤ 2*s.v) :
    volume (cell h s) = ENNReal.ofReal (((s.b:ℝ)-s.a) * (s.u+s.v-h)) := by
  unfold cell
  rw [volume_closedTrapezoid _ _ _ _ _ _ (by exact_mod_cast hab)
    (by exact_mod_cast (show h-s.u ≤ s.u by omega))
    (by exact_mod_cast (show h-s.v ≤ s.v by omega))]
  congr 1
  ring

private def areaNat (h : ℤ) (s : Strip) : ℕ := ((s.b-s.a)*(s.u+s.v-h)).toNat

private theorem cell_volume_nat (h : ℤ) (s : Strip) (hab : s.a < s.b) (h₀ : h ≤ 2*s.u)
    (h₁ : h ≤ 2*s.v) : volume (cell h s) = (areaNat h s : ENNReal) := by
  rw [cell_volume _ _ hab h₀ h₁]
  have hp : 0 ≤ (s.b-s.a)*(s.u+s.v-h) := mul_nonneg (by omega) (by omega)
  have e : ((areaNat h s : ℕ) : ℤ) = (s.b-s.a)*(s.u+s.v-h) := Int.toNat_of_nonneg hp
  have hcast : ((areaNat h s : ℕ) : ℝ) = ((s.b:ℝ)-s.a)*(s.u+s.v-h) := by exact_mod_cast e
  rw [←hcast]
  simp

theorem centered_cover_area : volume (⋃ i : Fin 10, cell 0 (centerStrip i)) = 186 := by
  rw [volume_iUnion_of_separated_fst (fun i : Fin 10 => cell 0 (centerStrip i)) (fun i => ((centerStrip i).a:ℝ)) (fun i => ((centerStrip i).b:ℝ))
    (fun _ => (isClosed_closedTrapezoid _ _ _ _ _ _).measurableSet)
    (fun _ _ hp => hp.1) (fun i j h => by dsimp only; exact_mod_cast strip_order.1 i j h)]
  simp_rw [cell_volume_nat _ _ (strip_data.1 _).1 (strip_data.1 _).2.1 (strip_data.1 _).2.2]
  exact_mod_cast (show (∑ i : Fin 10, areaNat 0 (centerStrip i)) = 186 by decide +kernel)

theorem shifted_cover_area : volume (⋃ i : Fin 7, cell 1 (shiftedStrip i)) = 189 := by
  rw [volume_iUnion_of_separated_fst (fun i : Fin 7 => cell 1 (shiftedStrip i)) (fun i => ((shiftedStrip i).a:ℝ)) (fun i => ((shiftedStrip i).b:ℝ))
    (fun _ => (isClosed_closedTrapezoid _ _ _ _ _ _).measurableSet)
    (fun _ _ hp => hp.1) (fun i j h => by dsimp only; exact_mod_cast strip_order.2 i j h)]
  simp_rw [cell_volume_nat _ _ (strip_data.2 _).1 (strip_data.2 _).2.1 (strip_data.2 _).2.2]
  exact_mod_cast (show (∑ i : Fin 7, areaNat 1 (shiftedStrip i)) = 189 by decide +kernel)

/-- Radius eight gives a strict increase in ordinary planar Lebesgue area
when the disk center moves from a lattice point to the middle of a unit square. -/
theorem huber_counterexample :
    hullArea (0,0) 8 ≤ 186 ∧ 189 ≤ hullArea (1/2,1/2) 8 := by
  exact ⟨(measure_mono centered_subset).trans_eq centered_cover_area,
    shifted_cover_area.symm.trans_le (measure_mono shifted_superset)⟩

theorem strict_increase : hullArea (0,0) 8 < hullArea (1/2,1/2) 8 :=
  lt_of_le_of_lt huber_counterexample.1 (lt_of_lt_of_le (by norm_num) huber_counterexample.2)

#print axioms strict_increase
end HuberDisk
