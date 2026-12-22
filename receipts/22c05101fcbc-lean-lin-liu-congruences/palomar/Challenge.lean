module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 22c05101fcbc; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Solution.sigmaMexTwoOdd
--   Solution.DivBy
--   Solution.e2
--   Solution.Gser
--   Solution.F
--   Solution.aser
--   Solution.tri
--   Solution.Sj
--   Solution.cnt
--   Solution.Pser
--   Solution.cA
--   Solution.phiM
--   Solution.psi
--   Solution.jac
--   Solution.GaussPhi
--   Solution.GaussPsi
--   Solution.JacobiCube
--   Solution.Classical
--   Solution.hser

theorem Solution.lin_liu_congruences :
    ∀ (n : ℕ),
      4 ∣ Solution.sigmaMexTwoOdd (10 * n + 2) ∧
        4 ∣ Solution.sigmaMexTwoOdd (10 * n + 6) ∧
          4 ∣ Solution.sigmaMexTwoOdd (14 * n + 2) ∧
            4 ∣ Solution.sigmaMexTwoOdd (14 * n + 10) ∧
              4 ∣ Solution.sigmaMexTwoOdd (14 * n + 12) ∧
                8 ∣ Solution.sigmaMexTwoOdd (8 * n + 6) ∧ 16 ∣ Solution.sigmaMexTwoOdd (8 * n + 7) := by
  sorry

theorem Solution.conjecture_1_1 :
    ∀ (a b k : ℕ),
      (a, b, k) ∈ {(10, 2, 2), (10, 6, 2), (14, 2, 2), (14, 10, 2), (14, 12, 2), (8, 6, 3), (8, 7, 4)} →
        ∀ (n : ℕ), 2 ^ k ∣ Solution.sigmaMexTwoOdd (a * n + b) := by
  sorry

theorem Solution.frob :
    ∀ (S : PowerSeries ℤ), Solution.DivBy 2 (S ^ 2 - Solution.e2 S) := by
  sorry

theorem Solution.genfun_sigma :
    Solution.Gser * Solution.F ^ 2 = Solution.e2 Solution.aser := by
  sorry

theorem Solution.removeEquiv :
    (a j : ℕ) →
      Solution.tri j ≤ a → { p // Solution.Sj j ≤ p.parts } ≃ (a - Solution.tri j).Partition := by
  sorry

theorem Solution.cnt_eq_coeff :
    ∀ (a j : ℕ),
      ↑(Solution.cnt a j) = (PowerSeries.coeff a) (PowerSeries.X ^ Solution.tri j * Solution.Pser) := by
  sorry

theorem Solution.sigma_eq :
    ∀ (n : ℕ),
      ↑(Solution.sigmaMexTwoOdd n) =
        ∑ j ∈ Finset.range (n + 1),
          Solution.cA j * ∑ a ∈ Finset.range (n + 1), ↑(Solution.cnt a j) * ↑(Solution.cnt (n - a) j) := by
  sorry

theorem Solution.gauss_phi :
    Solution.phiM * Solution.e2 Solution.F = Solution.F ^ 2 := by
  sorry

theorem Solution.gauss_psi :
    Solution.psi * Solution.F = Solution.e2 Solution.F ^ 2 := by
  sorry

theorem Solution.gauss_cube :
    Solution.F ^ 3 = Solution.jac := by
  sorry

theorem Solution.gaussPhi_holds :
    Solution.GaussPhi := by
  sorry

theorem Solution.gaussPsi_holds :
    Solution.GaussPsi := by
  sorry

theorem Solution.jacobiCube_holds :
    Solution.JacobiCube := by
  sorry

theorem Solution.classical_holds :
    Solution.Classical := by
  sorry

theorem Solution.two_aser :
    2 * Solution.aser = Solution.psi + Solution.jac := by
  sorry

theorem Solution.four_hser :
    4 * Solution.hser = Solution.jac + 3 * Solution.psi := by
  sorry

end