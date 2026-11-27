module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9633d7889815; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   E9Elimination.Vec
--   E9Elimination.InPolytope
--   E9Elimination.IsEvenInt
--   E9Elimination.W
--   E9Elimination.HasSign
--   E9Elimination.IsBent
--   E9Elimination.wt

theorem E9Elimination.e9_complete_elimination :
    ∀ (w : E9Elimination.Vec 6 → ℝ),
      E9Elimination.InPolytope 3 8 8 w → E9Elimination.IsEvenInt w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E9Elimination.e9_complete_elimination_l2 :
    ∀ (w : E9Elimination.Vec 6 → ℝ),
      E9Elimination.InPolytope 3 8 8 w → E9Elimination.IsEvenInt w → ∑ z, w z ^ 2 < 3648 := by
  sorry

theorem E9Elimination.class_Ib_exact_parabola_all_delta :
    ∀ (g : E9Elimination.Vec 6 → ZMod 2),
      (∀ (ω : E9Elimination.Vec 6), 8 ∣ E9Elimination.W g ω - 4) →
        |E9Elimination.W g 0| = 4 →
          (∀ (ω : E9Elimination.Vec 6), |E9Elimination.W g ω| ≤ 12) →
            ∀ (K Δ : ℝ),
              0 ≤ K →
                0 ≤ Δ →
                  ∀ (w : E9Elimination.Vec 6 → ℝ),
                    E9Elimination.InPolytope 3 K Δ w → E9Elimination.HasSign g w → ∑ z, w z ^ 2 ≤ 56 * K ^ 2 + 7 / 8 * Δ ^ 2 := by
  sorry

theorem E9Elimination.e9_single_flip_bent :
    ∀ (B : E9Elimination.Vec 6 → ZMod 2),
      E9Elimination.IsBent B →
        ∀ (x₀ : E9Elimination.Vec 6) (w : E9Elimination.Vec 6 → ℝ),
          E9Elimination.InPolytope 3 8 8 w →
            E9Elimination.IsEvenInt w →
              E9Elimination.HasSign (fun z => B z + if z = x₀ then 1 else 0) w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E9Elimination.e9_double_flip_bent :
    ∀ (B : E9Elimination.Vec 6 → ZMod 2),
      E9Elimination.IsBent B →
        E9Elimination.W B 0 = 8 →
          ∀ (x₁ x₂ : E9Elimination.Vec 6),
            x₁ ≠ x₂ →
              B x₁ = 0 →
                B x₂ = 0 →
                  ∀ (w : E9Elimination.Vec 6 → ℝ),
                    E9Elimination.InPolytope 3 8 8 w →
                      E9Elimination.IsEvenInt w →
                        E9Elimination.HasSign (fun z => (B z + if z = x₁ then 1 else 0) + if z = x₂ then 1 else 0) w →
                          448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E9Elimination.e9_triple_flip_flat_bent :
    ∀ (B : E9Elimination.Vec 6 → ZMod 2),
      E9Elimination.IsBent B →
        E9Elimination.W B 0 = 8 →
          ∀ (x₀ p₁ p₂ p₃ : E9Elimination.Vec 6),
            p₁ + p₂ + p₃ = x₀ →
              p₁ ≠ p₂ →
                p₁ ≠ p₃ →
                  p₂ ≠ p₃ →
                    x₀ ≠ p₁ →
                      x₀ ≠ p₂ →
                        x₀ ≠ p₃ →
                          B x₀ = 0 →
                            B p₁ = 0 →
                              B p₂ = 0 →
                                B p₃ = 0 →
                                  ∀ (w : E9Elimination.Vec 6 → ℝ),
                                    E9Elimination.InPolytope 3 8 8 w →
                                      E9Elimination.IsEvenInt w →
                                        E9Elimination.HasSign (fun z => B z + if z = p₁ ∨ z = p₂ ∨ z = p₃ then 1 else 0) w →
                                          448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E9Elimination.class_Ib_6var_l1_52_3 :
    ∀ (g : E9Elimination.Vec 6 → ZMod 2),
      (∀ (ω : E9Elimination.Vec 6), 8 ∣ E9Elimination.W g ω - 4) →
        |E9Elimination.W g 0| = 4 →
          (∀ (ω : E9Elimination.Vec 6), |E9Elimination.W g ω| ≤ 12) →
            ∀ (K Δ : ℝ),
              0 ≤ K →
                0 ≤ Δ →
                  ∀ (w : E9Elimination.Vec 6 → ℝ),
                    E9Elimination.InPolytope 3 K Δ w → E9Elimination.HasSign g w → ∑ z, |w z| ≤ 52 * K + 3 * Δ := by
  sorry

theorem E9Elimination.class_IIb_6var_l1_54_3 :
    ∀ (g : E9Elimination.Vec 6 → ZMod 2) (x₀ : E9Elimination.Vec 6),
      (∀ (ω : E9Elimination.Vec 6), 8 ∣ E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω - 4) →
        |E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) 0| = 4 →
          (∀ (ω : E9Elimination.Vec 6), |E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω| ≤ 12) →
            ∀ (K Δ : ℝ),
              0 ≤ K →
                0 ≤ Δ →
                  ∀ (w : E9Elimination.Vec 6 → ℝ),
                    E9Elimination.InPolytope 3 K Δ w → E9Elimination.HasSign g w → ∑ z, |w z| ≤ 54 * K + 3 * Δ := by
  sorry

theorem E9Elimination.e9_class_IIb_elimination :
    ∀ (g : E9Elimination.Vec 6 → ZMod 2) (x₀ : E9Elimination.Vec 6),
      (∀ (ω : E9Elimination.Vec 6), 8 ∣ E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω - 4) →
        |E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) 0| = 4 →
          (∀ (ω : E9Elimination.Vec 6), |E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω| ≤ 12) →
            ∀ (w : E9Elimination.Vec 6 → ℝ),
              E9Elimination.InPolytope 3 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E9Elimination.e9_class_Ia_elimination :
    ∀ (g : E9Elimination.Vec 6 → ZMod 2),
      Even (E9Elimination.wt g) →
        |E9Elimination.W g 0| = 4 →
          (∀ (ω : E9Elimination.Vec 6), |E9Elimination.W g ω| ≤ 12) →
            (¬∀ (ω : E9Elimination.Vec 6), 8 ∣ E9Elimination.W g ω - 4) →
              ∀ (w : E9Elimination.Vec 6 → ℝ),
                E9Elimination.InPolytope 3 8 8 w →
                  E9Elimination.IsEvenInt w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E9Elimination.e9_class_IIa_elimination :
    ∀ (g : E9Elimination.Vec 6 → ZMod 2) (x₀ : E9Elimination.Vec 6),
      |E9Elimination.W g 0| = 2 ∨ |E9Elimination.W g 0| = 6 →
        (∀ (ω : E9Elimination.Vec 6), |E9Elimination.W g ω| ≤ 14) →
          (∀ (ω : E9Elimination.Vec 6), 8 ∣ E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω) →
            ∀ (w : E9Elimination.Vec 6 → ℝ),
              E9Elimination.InPolytope 3 8 8 w →
                E9Elimination.IsEvenInt w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E9Elimination.double_flip_bent_12freq_bound :
    ∀ (B : E9Elimination.Vec 6 → ZMod 2),
      E9Elimination.IsBent B →
        E9Elimination.W B 0 = 8 →
          ∀ (x₁ x₂ : E9Elimination.Vec 6),
            x₁ ≠ x₂ →
              B x₁ = 0 →
                B x₂ = 0 →
                  ∀ (K Δ : ℝ),
                    0 ≤ K →
                      0 ≤ Δ →
                        ∀ (w : E9Elimination.Vec 6 → ℝ),
                          E9Elimination.InPolytope 3 K Δ w →
                            E9Elimination.HasSign (fun z => (B z + if z = x₁ then 1 else 0) + if z = x₂ then 1 else 0) w →
                              4 * (|w x₁| + |w x₂|) ≤ 3 * Δ + 2 * ∑ z with B z = 1, (K - |w z|) := by
  sorry

end