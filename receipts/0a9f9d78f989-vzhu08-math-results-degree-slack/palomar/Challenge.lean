module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 0a9f9d78f989; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem AstraLive.degree_slack :
    ∀ (N s D U A : ℝ),
      2 ≤ N →
        1 ≤ s →
          U ≤ D * (N - 1 + 2 * s) →
            N * U ≤ N * ((N - 1) ^ 2 + (N - 1) * s) + 2 * s ^ 2 →
              2 * A ≤ 2 * (N + s + (N - 1 + 2 * s)) + (N - 1 + 2 * s) ^ 2 + U →
                6 * N * A + N * (N - 1 + 2 * s) * (N - 1 + 2 * s - D) ≤ 6 * (N + s) ^ 3 := by
  sorry

theorem AstraLive.leaf_gain :
    ∀ (x l a b c d e q : ℝ),
      0 < x →
        0 < l →
          l ≤ a →
            l ≤ b →
              l ≤ c →
                l ≤ d →
                  l ≤ e →
                    l + d ≤ a + b →
                      l + e ≤ d + c → c ≤ q → l * l * e / (1 + x * (l + l + e)) ≤ a * b * q / (1 + x * (a + b + q)) := by
  sorry

end