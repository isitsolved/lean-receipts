module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b90ace7d375c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Solution.RankAtLeastFour
--   Solution.Defs.Points
--   Solution.toSource
--   Solution.ptT1
--   Solution.ptT2
--   Solution.ptT3
--   Solution.ModelIsSourceCurve
--   Solution.ta
--   Solution.tb
--   Solution.tc
--   Solution.fE
--   Solution.e1
--   Solution.e2
--   Solution.e3
--   Solution.Defs.E4k
--   Solution.Defs.kSub
--   Solution.kOf
--   Solution.sOf
--   Solution.D
--   Solution.ptS1
--   Solution.ptS2
--   Solution.ptS3
--   Solution.uInv
--   Solution.mK
--   Solution.Qm
--   Solution.Wm.toAffine.Nonsingular
--   Solution.IsSplit
--   Solution.k2Of
--   Solution.Dp

theorem Solution.rankAtLeastFour :
    Solution.RankAtLeastFour := by
  sorry

theorem Solution.two_primary_torsion :
    (∀ (g : Solution.Defs.Points) (n : ℕ), 2 ^ n • g = 0 → 2 • g = 0) ∧
      (∀ (g : Solution.Defs.Points),
          2 • g = 0 →
            g = 0 ∨
              g = Solution.toSource Solution.ptT1 ∨
                g = Solution.toSource Solution.ptT2 ∨ g = Solution.toSource Solution.ptT3) ∧
        (2 • Solution.toSource Solution.ptT1 = 0 ∧
            2 • Solution.toSource Solution.ptT2 = 0 ∧ 2 • Solution.toSource Solution.ptT3 = 0) ∧
          Solution.toSource Solution.ptT1 ≠ 0 ∧
            Solution.toSource Solution.ptT2 ≠ 0 ∧
              Solution.toSource Solution.ptT3 ≠ 0 ∧
                Solution.toSource Solution.ptT1 ≠ Solution.toSource Solution.ptT2 ∧
                  Solution.toSource Solution.ptT1 ≠ Solution.toSource Solution.ptT3 ∧
                    Solution.toSource Solution.ptT2 ≠ Solution.toSource Solution.ptT3 := by
  sorry

theorem Solution.lemma1_model :
    Solution.ModelIsSourceCurve ∧
      (∀ (F : Type) [inst : Field F] [CharZero F] (k u x y : F),
          Solution.ta k * Solution.tb k * Solution.tc k ≠ 0 →
            u ≠ 0 →
              (y ^ 2 = Solution.fE k x ↔
                (u ^ 3 * (Solution.ta k * Solution.tb k * Solution.tc k) * y) ^ 2 =
                  (u ^ 2 * (Solution.ta k * Solution.tb k * Solution.tc k) * x - u ^ 2 * Solution.e1 k) *
                      (u ^ 2 * (Solution.ta k * Solution.tb k * Solution.tc k) * x - u ^ 2 * Solution.e2 k) *
                    (u ^ 2 * (Solution.ta k * Solution.tb k * Solution.tc k) * x - u ^ 2 * Solution.e3 k))) ∧
        (Solution.Defs.E4k Solution.Defs.kSub).Δ ≠ 0 ∧
          (∀ (q : ℚ), Solution.Defs.kSub ≠ ↑q) ∧ Solution.kOf 0 = -3 / 17 ∧ Solution.kOf 1 = -11 / 60 := by
  sorry

theorem Solution.lemma2_formulas :
    (∀ (F : Type) [inst : Field F] [CharZero F] (k : F),
        Solution.ta k * Solution.tb k + 1 = (15 * k + 4) ^ 2 ∧
          Solution.ta k * Solution.tc k + 1 = (24 * k + 7) ^ 2 ∧ Solution.tb k * Solution.tc k + 1 = (40 * k + 9) ^ 2) ∧
      (∀ (F : Type) [inst : Field F] [CharZero F] (k : F),
          40 * Solution.ta k + 24 * Solution.tb k - 15 * Solution.tc k = 0) ∧
        (∀ (F : Type) [inst : Field F] [CharZero F] (m : F),
            m ^ 2 + 119 ≠ 0 →
              Solution.sOf m ^ 2 = Solution.D (Solution.kOf m) ∧ Solution.sOf m = m * (Solution.kOf m + 1)) ∧
          (∀ (F : Type) [inst : Field F] [CharZero F] (m : F),
              m ^ 2 + 119 ≠ 0 →
                Solution.ta (Solution.kOf m) = -6 * (m ^ 2 - 28) / (m ^ 2 + 119) ∧
                  Solution.tb (Solution.kOf m) = -10 * (2 * m ^ 2 - 7) / (m ^ 2 + 119) ∧
                    Solution.tc (Solution.kOf m) = -16 * (3 * m ^ 2 - 35) / (m ^ 2 + 119)) ∧
            (∀ (F : Type) [inst : Field F] [CharZero F] (m : F),
                m ^ 2 + 119 ≠ 0 →
                  3 * m ^ 2 - 35 ≠ 0 →
                    -8 / Solution.tc (Solution.kOf m) = (m ^ 2 + 119) / (2 * (3 * m ^ 2 - 35)) ∧
                      -8 * Solution.sOf m / Solution.tc (Solution.kOf m) = 49 * m / (3 * m ^ 2 - 35) ∧
                        (49 * m / (3 * m ^ 2 - 35)) ^ 2 =
                          Solution.fE (Solution.kOf m) ((m ^ 2 + 119) / (2 * (3 * m ^ 2 - 35)))) ∧
              (∀ (F : Type) [inst : Field F] [CharZero F] (m : F),
                  m ^ 2 + 119 ≠ 0 →
                    m ^ 2 - 28 ≠ 0 →
                      -3 / (10 * Solution.ta (Solution.kOf m)) = (m ^ 2 + 119) / (20 * (m ^ 2 - 28)) ∧
                        -3 * Solution.sOf m / (10 * Solution.ta (Solution.kOf m)) = 49 * m / (10 * (m ^ 2 - 28)) ∧
                          (49 * m / (10 * (m ^ 2 - 28))) ^ 2 =
                            Solution.fE (Solution.kOf m) ((m ^ 2 + 119) / (20 * (m ^ 2 - 28)))) ∧
                (∀ (F : Type) [inst : Field F] [CharZero F] (m : F),
                    m ^ 2 + 119 ≠ 0 →
                      2 * m ^ 2 - 7 ≠ 0 →
                        -5 / (12 * Solution.tb (Solution.kOf m)) = (m ^ 2 + 119) / (24 * (2 * m ^ 2 - 7)) ∧
                          -5 * Solution.sOf m / (12 * Solution.tb (Solution.kOf m)) = 49 * m / (12 * (2 * m ^ 2 - 7)) ∧
                            (49 * m / (12 * (2 * m ^ 2 - 7))) ^ 2 =
                              Solution.fE (Solution.kOf m) ((m ^ 2 + 119) / (24 * (2 * m ^ 2 - 7)))) ∧
                  (∀ (m : ℚ),
                      m ^ 2 < 7 / 2 →
                        -1 / 5 < Solution.kOf m ∧
                          Solution.kOf m ≤ -3 / 17 ∧
                            0 < Solution.ta (Solution.kOf m) ∧
                              0 < Solution.tb (Solution.kOf m) ∧ 0 < Solution.tc (Solution.kOf m)) ∧
                    Solution.kOf 1 = -11 / 60 ∧
                      Solution.ta (Solution.kOf 1) = 27 / 20 ∧
                        Solution.tb (Solution.kOf 1) = 5 / 12 ∧ Solution.tc (Solution.kOf 1) = 64 / 15 := by
  sorry

theorem Solution.lemma3_points :
    ∀ (F : Type) [inst : Field F] [CharZero F] (k : F),
      (Solution.tc k ≠ 0 → Solution.fE k (-8 / Solution.tc k) = Solution.D k * (-8 / Solution.tc k) ^ 2) ∧
        (Solution.ta k ≠ 0 → Solution.fE k (-3 / (10 * Solution.ta k)) = Solution.D k * (-3 / (10 * Solution.ta k)) ^ 2) ∧
          (Solution.tb k ≠ 0 → Solution.fE k (-5 / (12 * Solution.tb k)) = Solution.D k * (-5 / (12 * Solution.tb k)) ^ 2) := by
  sorry

theorem Solution.s_sum :
    Solution.ptS1 + Solution.ptS2 + Solution.ptS3 = 0 := by
  sorry

theorem Solution.lemma5_bridge :
    Solution.uInv = (Solution.mK ^ 2 + 119)⁻¹ ∧
      (∀ (x y : Solution.Qm) (h : Solution.Wm.toAffine.Nonsingular x y),
          ∃ (h' :
            (Solution.Defs.E4k Solution.Defs.kSub).toAffine.Nonsingular (Solution.uInv ^ 2 * x) (Solution.uInv ^ 3 * y)),
            Solution.toSource (WeierstrassCurve.Affine.Point.some x y h) =
              WeierstrassCurve.Affine.Point.some (Solution.uInv ^ 2 * x) (Solution.uInv ^ 3 * y) h') ∧
        Function.Bijective ⇑Solution.toSource := by
  sorry

theorem Solution.descentHom :
    {K : Type u_1} →
      [inst : Field K] →
        {W : WeierstrassCurve.Affine K} →
          {e e' e'' : K} →
            [inst_1 : DecidableEq K] →
              Solution.IsSplit W e e' e'' →
                (e - e') * (e - e'') ≠ 0 →
                  (π : K → ZMod 2) → (∀ (a b : K), a ≠ 0 → b ≠ 0 → π (a * b) = π a + π b) → W.Point →+ ZMod 2 := by
  sorry

theorem Solution.two_torsion_source :
    ∀ (g : Solution.Defs.Points),
      2 • g = 0 →
        g = 0 ∨
          g = Solution.toSource Solution.ptT1 ∨ g = Solution.toSource Solution.ptT2 ∨ g = Solution.toSource Solution.ptT3 := by
  sorry

theorem Solution.linearIndependent_of_descent :
    ∀ {G : Type u_1} {V : Type u_2} {ι : Type u_3} [inst : AddCommGroup G]
      [inst_1 : AddCommGroup V] [inst_2 : Module (ZMod 2) V] [inst_3 : Fintype ι] (Φ : G →+ V) (Q : ι → G),
      (∀ (g : G), 2 • g = 0 → g ≠ 0 → Φ g ≠ 0) →
        (∀ (c : ι → ZMod 2) (g : G), 2 • g = 0 → ∑ i, c i • Φ (Q i) = Φ g → c = 0) → LinearIndependent ℤ Q := by
  sorry

theorem Solution.rankAtLeastFour_second :
    4 ≤ Module.rank ℤ (Solution.Defs.E4k (Solution.k2Of Solution.mK)).toAffine.Point := by
  sorry

theorem Solution.no_common_square :
    ∀ (k : ℚ), ¬(IsSquare (Solution.D k) ∧ IsSquare (Solution.Dp k)) := by
  sorry

end