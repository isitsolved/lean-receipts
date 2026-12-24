module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt fef1d2d83b54; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ThreeChords.tri

theorem ThreeChords.choose :
    ∀ (s L R l r : ℝ),
      0 < s →
        1 + 1 / s < s →
          l < r →
            (max L (1 - s * r) + 1 / s < min R (s * (1 - l)) ↔
              ∃ x z, L < x ∧ x + 1 / s < R ∧ l < z ∧ z < r ∧ 1 < x + s * z ∧ x + s * z < s - 1 / s) := by
  sorry

theorem ThreeChords.project :
    ∀ (s a c e w x z L R l r : ℝ),
      0 < s →
        1 + 1 / s < s →
          0 < a →
            1 ≤ c →
              a * c ≤ a * a - 1 →
                0 ≤ e →
                  1 / s < w →
                    e + a * w ≤ 1 →
                      x + a * z = (a + 1) * e + a * c * w →
                        L ≤ x →
                          x + w ≤ R →
                            l ≤ r →
                              (a + 1) * (x + s * l) ≤ (s + 1) * (x + a * z) →
                                (s + 1) * (x + w + a * z) ≤ (a + 1) * (x + w + s * r) →
                                  max L (1 - s * r) + 1 / s < min R (s * (1 - l)) := by
  sorry

theorem ThreeChords.turn :
    ∀ (a b c d t Q : ℝ),
      t ≤ 1 →
        t ≤ b → t ≤ c → t ≤ Q - c - d → t ≤ Q - b - a → Q < 4 * t → 1 < a + b → 1 < c + d → 0 < b * c - (a - 1) * (d - 1) := by
  sorry

theorem ThreeChords.stretch :
    ∀ (s x z k : ℝ),
      1 < s →
        1 < k →
          1 < x + s * z →
            x + s * z < s - 1 / s →
              have A := (x, -s * k);
              have B := (x + 1 / s, -s * k);
              have C := (1, 0);
              have D := (z, k);
              have E := (0, 0);
              1 < ThreeChords.tri A B C ∧
                1 < ThreeChords.tri A B D ∧
                  1 < ThreeChords.tri A B E ∧
                    1 < ThreeChords.tri A C D ∧
                      1 < ThreeChords.tri A C E ∧
                        1 < ThreeChords.tri A D E ∧
                          1 < ThreeChords.tri B C D ∧
                            1 < ThreeChords.tri B C E ∧ 1 < ThreeChords.tri B D E ∧ 1 < ThreeChords.tri C D E := by
  sorry

end