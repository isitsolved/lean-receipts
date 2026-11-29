module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt da7c3142d816; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   OpenMath.Chukhin261106231OvConstDepth.DeMorganCircuit
--   OpenMath.Chukhin261106231OvConstDepth.kOVVar
--   OpenMath.Chukhin261106231OvConstDepth.kOVFlat
--   OpenMath.Chukhin261106231OvConstDepth.sigma4Circuit
--   OpenMath.Chukhin261106231OvConstDepth.GateKind.or
--   OpenMath.Hirsch261124548PhpThrRes.PartialMatching
--   OpenMath.Hirsch261124548PhpThrRes.ThrProof
--   OpenMath.Hirsch261124548PhpThrRes.phpCNF
--   OpenMath.Hirsch261124548PhpThrRes.IsHeavy
--   OpenMath.OeisA061313.IsCanonicalHirzebruch
--   OpenMath.OeisA061313.hirzebruchEval
--   OpenMath.OeisA061313.sternBrocotFrac
--   OpenMath.OeisA061313.a061313
--   OpenMath.OeisA100691.aOEIS
--   OpenMath.OeisA100691.A193641
--   OpenMath.OeisA100691.sawCount
--   OpenMath.OeisA125790.rowGF
--   OpenMath.OeisA125790.kurkovNum
--   OpenMath.OeisA177259.a177259
--   OpenMath.OeisA177260.a177260
--   OpenMath.OeisA360949.a360949
--   OpenMath.OeisA360949.IsA161674
--   OpenMath.OeisA379818.a379818
--   OpenMath.OeisA386251.a386251
--   OpenMath.OeisA394511.a394511

theorem OpenMath.Chukhin261106231OvConstDepth.theorem1_part3_all_depth3 :
    ∀ {k n d : ℕ},
      2 ≤ k →
        2 ≤ n →
          ∀
            (C :
              OpenMath.Chukhin261106231OvConstDepth.DeMorganCircuit (OpenMath.Chukhin261106231OvConstDepth.kOVVar k n d)),
            C.depth ≤ 3 →
              (∀ (x : OpenMath.Chukhin261106231OvConstDepth.kOVVar k n d → Bool),
                  C.eval x = OpenMath.Chukhin261106231OvConstDepth.kOVFlat k n d x) →
                2 * (k * ⌈↑k * Real.logb 2 ↑n⌉₊) ≤ n →
                  k * (1 + ⌈Real.logb 2 ↑(k * ⌈↑k * Real.logb 2 ↑n⌉₊)⌉₊) ≤ d →
                    (n / (k * ⌈↑k * Real.logb 2 ↑n⌉₊)) ^ k < C.numGates := by
  sorry

theorem OpenMath.Chukhin261106231OvConstDepth.theorem2_sigma4_upper_bound :
    ∀ {k n d : ℕ},
      2 ≤ k →
        1 ≤ n →
          1 ≤ d →
            have C := OpenMath.Chukhin261106231OvConstDepth.sigma4Circuit k n d;
            C.depth ≤ 4 ∧
              C.hasTopKind OpenMath.Chukhin261106231OvConstDepth.GateKind.or ∧
                C.numGates ≤ 1 + k ^ d + k * (2 ^ d - 1) + k * n * (2 ^ d - d - 1) ∧
                  ∀ (A : OpenMath.Chukhin261106231OvConstDepth.kOVVar k n d → Bool),
                    C.eval A = OpenMath.Chukhin261106231OvConstDepth.kOVFlat k n d A := by
  sorry

theorem OpenMath.Hirsch261124548PhpThrRes.hirsch_php_thrres_upper_bound :
    ∀ (n : ℕ),
      2 ≤ n →
        ∃ π,
          π.IsRefutation ∧
            2 * π.lines.length = 3 * n ^ 3 + 7 * n ^ 2 + 6 * n + 4 ∧
              π.lines.length = (3 * n ^ 3 + 7 * n ^ 2 + 6 * n + 4) / 2 ∧
                π.df = ↑n + 1 ∧ π.AllCoeffsZeroOne ∧ π.unarySize ≤ π.lines.length * (2 * n ^ 2 + 3 * n + 2) := by
  sorry

theorem OpenMath.Hirsch261124548PhpThrRes.part2_deterministic_heavy_line_survival :
    ∀ {n : ℕ},
      400 ≤ n →
        ∀ (ρ : OpenMath.Hirsch261124548PhpThrRes.PartialMatching n ((n + 1) / 2))
          (π : OpenMath.Hirsch261124548PhpThrRes.ThrProof (OpenMath.Hirsch261124548PhpThrRes.phpCNF n)),
          π.IsRefutation → ∃ L ∈ π.lines, OpenMath.Hirsch261124548PhpThrRes.IsHeavy L ∧ 1 ≤ ρ.restrictThresh L := by
  sorry

theorem OpenMath.OeisA061313.zabolotskii_conjecture_A061313 :
    ∀ {n : ℕ},
      2 ≤ n →
        ∃! cs,
          OpenMath.OeisA061313.IsCanonicalHirzebruch cs ∧
            OpenMath.OeisA061313.hirzebruchEval cs = OpenMath.OeisA061313.sternBrocotFrac n ∧
              cs.sum = ↑(OpenMath.OeisA061313.a061313 n) + 2 := by
  sorry

theorem OpenMath.OeisA100691.aOEIS_eq_A193641_sub_three :
    ∀ (n : ℕ),
      1 ≤ n → OpenMath.OeisA100691.aOEIS n = OpenMath.OeisA100691.A193641 (n + 2) - 3 := by
  sorry

theorem OpenMath.OeisA100691.not_mathar_combinatorial_conjecture :
    ¬∀ (n : ℕ),
        1 ≤ n → OpenMath.OeisA100691.sawCount n = OpenMath.OeisA100691.A193641 (n + 2) - 3 := by
  sorry

theorem OpenMath.OeisA125790.kurkov_row_gf :
    ∀ {n : ℕ},
      1 ≤ n → OpenMath.OeisA125790.rowGF n = OpenMath.OeisA125790.kurkovNum n * ((1 - PowerSeries.X) ^ (n + 1))⁻¹ := by
  sorry

theorem OpenMath.OeisA177259.mathar_conjecture_A177259 :
    ∀ (n : ℕ),
      6 ≤ n →
        OpenMath.OeisA177259.a177259 n =
          (↑n - 1) * OpenMath.OeisA177259.a177259 (n - 1) + (↑n - 1) * OpenMath.OeisA177259.a177259 (n - 2) +
                OpenMath.OeisA177259.a177259 (n - 3) +
              (↑n - 1) * OpenMath.OeisA177259.a177259 (n - 4) +
            2 * OpenMath.OeisA177259.a177259 (n - 6) := by
  sorry

theorem OpenMath.OeisA177260.mathar_conjecture_A177260 :
    ∀ (n : ℕ),
      8 ≤ n →
        OpenMath.OeisA177260.a177260 n =
          (↑n - 1) * OpenMath.OeisA177260.a177260 (n - 1) + (↑n - 1) * OpenMath.OeisA177260.a177260 (n - 2) +
                2 * OpenMath.OeisA177260.a177260 (n - 4) +
              (↑n - 1) * OpenMath.OeisA177260.a177260 (n - 5) +
            3 * OpenMath.OeisA177260.a177260 (n - 8) := by
  sorry

theorem OpenMath.OeisA360949.hanna_conjecture_A360949 :
    OpenMath.OeisA360949.a360949 0 = 1 ∧
      ∀ (n : ℕ),
        1 ≤ n →
          ((∃ m, n = 2 * m + 1 ∧ OpenMath.OeisA360949.IsA161674 m) → OpenMath.OeisA360949.a360949 n ≡ 2 [ZMOD 4]) ∧
            ((¬∃ m, n = 2 * m + 1 ∧ OpenMath.OeisA360949.IsA161674 m) → OpenMath.OeisA360949.a360949 n ≡ 0 [ZMOD 4]) := by
  sorry

theorem OpenMath.OeisA379818.kurkov_conjecture_A379818 :
    ∀ (m k : ℕ),
      OpenMath.OeisA379818.a379818 (2 ^ m * (2 * k + 1)) =
        ∑ j ∈ Finset.range (m + 1), ((m + 2).choose (j + 1) - m.choose j) * OpenMath.OeisA379818.a379818 (2 ^ j * k) := by
  sorry

theorem OpenMath.OeisA386251.not_a386251_conjecture :
    ¬∀ (n : ℕ), 6 ≤ n → ∃ W, W.totalLength = OpenMath.OeisA386251.a386251 n := by
  sorry

theorem OpenMath.OeisA394511.not_exley_conjecture_recurrence :
    ¬∀ (n : ℕ),
        11 ≤ n → OpenMath.OeisA394511.a394511 n = OpenMath.OeisA394511.a394511 (n - 5) + 2 := by
  sorry

end