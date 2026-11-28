module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 48c2af28bc08; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   CubeSpectrum.Cube
--   CubeSpectrum.moments
--   CubeSpectrum.coordinates
--   CubeSpectrum.kernel
--   CubeSpectrum.dist
--   CubeSpectrum.form
--   CubeSpectrum.W
--   CubeSpectrum.eigen
--   CubeSpectrum.top
--   CubeSpectrum.common
--   CubeSpectrum.cubic
--   CubeSpectrum.PSD
--   CubeSpectrum.PD

theorem CubeSpectrum.coordinate_entry :
    ∀ (r : ℝ) (x y : CubeSpectrum.Cube 8),
      1 / (CubeSpectrum.moments (CubeSpectrum.coordinates 8 r x y)).2 =
        CubeSpectrum.kernel (r ^ 2) (CubeSpectrum.dist 8 x y) := by
  sorry

theorem CubeSpectrum.diagonal :
    ∀ (n : ℕ) (f : ℕ → ℝ) (a : CubeSpectrum.Cube n → ℝ),
      CubeSpectrum.form n f (CubeSpectrum.W n a) = 2 ^ n * ∑ s, CubeSpectrum.eigen n f s * a s ^ 2 := by
  sorry

theorem CubeSpectrum.nonparity_positive :
    ∀ {u : ℝ},
      0 < u →
        u < 1 → ∀ (s : CubeSpectrum.Cube 8), s ≠ CubeSpectrum.top 8 → 0 < CubeSpectrum.eigen 8 (CubeSpectrum.kernel u) s := by
  sorry

theorem CubeSpectrum.parity_formula :
    ∀ {u : ℝ},
      0 < u →
        u < 1 →
          CubeSpectrum.eigen 8 (CubeSpectrum.kernel u) (CubeSpectrum.top 8) =
            505774080 * u ^ 8 * (1 - u ^ 2) / CubeSpectrum.common u * CubeSpectrum.cubic (u ^ 2) := by
  sorry

theorem CubeSpectrum.unique_crossing :
    ∃! z, z ∈ Set.Ioo 0 1 ∧ CubeSpectrum.cubic z = 0 := by
  sorry

theorem CubeSpectrum.radius_threshold :
    ∀ {z r : ℝ},
      z ∈ Set.Ioo 0 1 →
        CubeSpectrum.cubic z = 0 →
          0 < r → r < 1 → (CubeSpectrum.PSD (r ^ 2) ↔ z ≤ r ^ 4) ∧ (CubeSpectrum.PD (r ^ 2) ↔ z < r ^ 4) := by
  sorry

theorem CubeSpectrum.boundary_null :
    ∀ {u : ℝ},
      0 < u →
        u < 1 →
          CubeSpectrum.cubic (u ^ 2) = 0 →
            ∀ (a : CubeSpectrum.Cube 8 → ℝ),
              CubeSpectrum.form 8 (CubeSpectrum.kernel u) (CubeSpectrum.W 8 a) = 0 ↔
                ∀ (s : CubeSpectrum.Cube 8), s ≠ CubeSpectrum.top 8 → a s = 0 := by
  sorry

end