module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 181c1f86f2ae; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   TetrahedronPackingDensity.IsRegularTetrahedron
--   TetrahedronPackingDensity.stdRegularTetrahedron
--   TetrahedronPackingDensity.E3
--   TetrahedronPackingDensity.closedCube
--   TetrahedronPackingDensity.IsTetrahedronPacking
--   TetrahedronPackingDensity.packingDensityUpperBound
--   TetrahedronPackingDensity.uniformUpperBallPackingDensity
--   TetrahedronPackingDensity.upperBallPackingDensity
--   TetrahedronPackingDensity.uniformUpperCubePackingDensity
--   TetrahedronPackingDensity.upperCubePackingDensity

theorem TetrahedronPackingDensity.isRegularTetrahedron_std :
    ∀ {a : ℝ},
      0 < a → TetrahedronPackingDensity.IsRegularTetrahedron a (TetrahedronPackingDensity.stdRegularTetrahedron a) := by
  sorry

theorem TetrahedronPackingDensity.IsRegularTetrahedron.image_affineIsometryEquiv :
    ∀ {a : ℝ}
      {T : Set TetrahedronPackingDensity.E3},
      TetrahedronPackingDensity.IsRegularTetrahedron a T →
        ∀ (f : TetrahedronPackingDensity.E3 ≃ᵃⁱ[ℝ] TetrahedronPackingDensity.E3),
          TetrahedronPackingDensity.IsRegularTetrahedron a (⇑f '' T) := by
  sorry

theorem TetrahedronPackingDensity.IsRegularTetrahedron.smul :
    ∀ {a c : ℝ} {T : Set TetrahedronPackingDensity.E3},
      TetrahedronPackingDensity.IsRegularTetrahedron a T →
        0 < c → TetrahedronPackingDensity.IsRegularTetrahedron (c * a) ((fun x => c • x) '' T) := by
  sorry

theorem TetrahedronPackingDensity.IsRegularTetrahedron.volume_eq :
    ∀ {a : ℝ} {T : Set TetrahedronPackingDensity.E3},
      TetrahedronPackingDensity.IsRegularTetrahedron a T → MeasureTheory.volume T = ENNReal.ofReal (a ^ 3 / (6 * √2)) := by
  sorry

theorem TetrahedronPackingDensity.volume_closedCube :
    ∀ (c : TetrahedronPackingDensity.E3) {L : ℝ},
      0 ≤ L → MeasureTheory.volume (TetrahedronPackingDensity.closedCube c L) = ENNReal.ofReal (L ^ 3) := by
  sorry

theorem TetrahedronPackingDensity.isTetrahedronPacking_of_pairwise_disjoint :
    ∀ {ι : Type u_1} {a : ℝ}
      {T : ι → Set TetrahedronPackingDensity.E3},
      (∀ (i : ι), TetrahedronPackingDensity.IsRegularTetrahedron a (T i)) →
        (Pairwise fun i j => Disjoint (T i) (T j)) → TetrahedronPackingDensity.IsTetrahedronPacking a T := by
  sorry

theorem TetrahedronPackingDensity.packingDensityUpperBound_lt_one_sub_ten_pow_neg_twelve :
    TetrahedronPackingDensity.packingDensityUpperBound <
        1 - 1 / 10 ^ 12 ∧
      1 - 1 / 10 ^ 12 < 1 - 26 / 10 ^ 26 := by
  sorry

theorem TetrahedronPackingDensity.uniformUpperBallPackingDensity_le :
    ∀ {ι : Type u_1} {a : ℝ}
      {T : ι → Set TetrahedronPackingDensity.E3},
      0 < a →
        TetrahedronPackingDensity.IsTetrahedronPacking a T →
          TetrahedronPackingDensity.uniformUpperBallPackingDensity T ≤ TetrahedronPackingDensity.packingDensityUpperBound := by
  sorry

theorem TetrahedronPackingDensity.upperBallPackingDensity_le :
    ∀ {ι : Type u_1} {a : ℝ}
      {T : ι → Set TetrahedronPackingDensity.E3},
      0 < a →
        TetrahedronPackingDensity.IsTetrahedronPacking a T →
          ∀ (c : TetrahedronPackingDensity.E3),
            TetrahedronPackingDensity.upperBallPackingDensity T c ≤ TetrahedronPackingDensity.packingDensityUpperBound := by
  sorry

theorem TetrahedronPackingDensity.uniformUpperCubePackingDensity_le :
    ∀ {ι : Type u_1} {a : ℝ}
      {T : ι → Set TetrahedronPackingDensity.E3},
      0 < a →
        TetrahedronPackingDensity.IsTetrahedronPacking a T →
          TetrahedronPackingDensity.uniformUpperCubePackingDensity T ≤ TetrahedronPackingDensity.packingDensityUpperBound := by
  sorry

theorem TetrahedronPackingDensity.upperCubePackingDensity_le :
    ∀ {ι : Type u_1} {a : ℝ}
      {T : ι → Set TetrahedronPackingDensity.E3},
      0 < a →
        TetrahedronPackingDensity.IsTetrahedronPacking a T →
          ∀ (c : TetrahedronPackingDensity.E3),
            TetrahedronPackingDensity.upperCubePackingDensity T c ≤ TetrahedronPackingDensity.packingDensityUpperBound := by
  sorry

end