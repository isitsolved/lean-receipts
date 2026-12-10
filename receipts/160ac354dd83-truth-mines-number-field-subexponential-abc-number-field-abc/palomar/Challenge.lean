module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 160ac354dd83; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   NumberFieldSubexponentialAbc.logarithmicRadical
--   NumberFieldSubexponentialAbc.absoluteLogHeight

theorem NumberFieldSubexponentialAbc.number_field_abc_subexponential_quantitative :
    ∀ (K : Type u_1) [inst : Field K]
      [inst_1 : NumberField K],
      ∃ C_K,
        0 < C_K ∧
          ∀ (x : K),
            x ≠ 0 →
              x ≠ 1 →
                have W := max (NumberFieldSubexponentialAbc.logarithmicRadical x) 16;
                (NumberFieldSubexponentialAbc.absoluteLogHeight x).posLog ≤ C_K * (W * Real.log (Real.log W) / Real.log W) := by
  sorry

theorem NumberFieldSubexponentialAbc.number_field_abc_subexponential :
    ∀ (K : Type u_1) [inst : Field K]
      [inst_1 : NumberField K] (ε : ℝ),
      0 < ε →
        ∃ C,
          0 < C ∧
            ∀ (x : K),
              x ≠ 0 →
                x ≠ 1 →
                  NumberFieldSubexponentialAbc.absoluteLogHeight x ≤
                    C * Real.exp (ε * NumberFieldSubexponentialAbc.logarithmicRadical x) := by
  sorry

theorem NumberFieldSubexponentialAbc.number_field_abc_triple_subexponential :
    ∀ (K : Type u_1) [inst : Field K]
      [inst_1 : NumberField K] (ε : ℝ),
      0 < ε →
        ∃ C,
          0 < C ∧
            ∀ (a b c : K),
              a ≠ 0 →
                b ≠ 0 →
                  c ≠ 0 →
                    a + b = c →
                      Height.logHeight ![a, b, c] / ↑(Module.finrank ℚ K) ≤
                        C * Real.exp (ε * NumberFieldSubexponentialAbc.logarithmicRadical (a / c)) := by
  sorry

end