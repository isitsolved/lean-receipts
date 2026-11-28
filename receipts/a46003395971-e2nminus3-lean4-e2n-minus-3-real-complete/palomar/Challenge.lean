module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a46003395971; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem E2nMinus3.e2n_minus_3_real_complete :
    ∀ {d : ℕ},
      4 ≤ d → ∀ (w : E9Elimination.Vec (2 * d) → ℝ), E9Elimination.InPolytope d 8 8 w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_real_complete_l2 :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (w : E9Elimination.Vec (2 * d) → ℝ), E9Elimination.InPolytope d 8 8 w → ∑ z, w z ^ 2 < 64 * 2 ^ (2 * d) - 448 := by
  sorry

theorem E2nMinus3.e2n_minus_3_all_dimensions_complete :
    ∀ {d : ℕ},
      3 ≤ d →
        ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
          E9Elimination.InPolytope d 8 8 w → E9Elimination.IsEvenInt w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_all_dimensions_l2 :
    ∀ {d : ℕ},
      3 ≤ d →
        ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
          E9Elimination.InPolytope d 8 8 w → E9Elimination.IsEvenInt w → ∑ z, w z ^ 2 < 64 * 2 ^ (2 * d) - 448 := by
  sorry

theorem E2nMinus3.bessel_l2_deficit_contradiction :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2) (w : E9Elimination.Vec (2 * d) → ℝ),
          E9Elimination.InPolytope d 8 8 w →
            E9Elimination.HasSign g w →
              ∀ (Hhat : E9Elimination.Vec (2 * d) → ℝ),
                0 ≤ (∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d) →
                  0 ≤
                      8 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) -
                          (8 * 2 ^ d + 8) / 2 ^ (2 * d) * ∑ ω ∈ Finset.univ.erase 0, |Hhat ω| -
                        56 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) / 2 ^ (2 * d) →
                    (448 - 3136 / 2 ^ (2 * d)) *
                          ((∑ ω, Hhat ω ^ 2) / 2 ^ (2 * d) -
                            ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) ^ 2 / 2 ^ (2 * d)) <
                        (8 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) -
                              (8 * 2 ^ d + 8) / 2 ^ (2 * d) * ∑ ω ∈ Finset.univ.erase 0, |Hhat ω| -
                            56 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) / 2 ^ (2 * d)) ^
                          2 →
                      448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.bessel_l2_deficit_simple :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2) (w : E9Elimination.Vec (2 * d) → ℝ),
          E9Elimination.InPolytope d 8 8 w →
            E9Elimination.HasSign g w →
              ∀ (Hhat : E9Elimination.Vec (2 * d) → ℝ),
                0 ≤ (∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d) →
                  0 ≤
                      8 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) -
                          (8 * 2 ^ d + 8) / 2 ^ (2 * d) * ∑ ω ∈ Finset.univ.erase 0, |Hhat ω| -
                        56 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) / 2 ^ (2 * d) →
                    448 *
                          ((∑ ω, Hhat ω ^ 2) / 2 ^ (2 * d) -
                            ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) ^ 2 / 2 ^ (2 * d)) <
                        (8 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) -
                              (8 * 2 ^ d + 8) / 2 ^ (2 * d) * ∑ ω ∈ Finset.univ.erase 0, |Hhat ω| -
                            56 * ((∑ ω, Hhat ω * ↑(E9Elimination.W g ω)) / 2 ^ (2 * d)) / 2 ^ (2 * d)) ^
                          2 →
                      448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_subcase_Ib_complete :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2),
          (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W g ω - 4) →
            |E9Elimination.W g 0| = 4 →
              (∀ (ω : E9Elimination.Vec (2 * d)), |E9Elimination.W g ω| ≤ 2 ^ d + 4) →
                ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                  E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIb_r_ge_3 :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2) (σ : ZMod 2),
          (∀ (ω : E9Elimination.Vec (2 * d)),
              E9Elimination.W g ω = E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω - 2 * E9Elimination.sgn σ) →
            (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω - 4) →
              E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) 0 = 4 →
                (∀ (ω : E9Elimination.Vec (2 * d)),
                    |E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω| ≤ 2 ^ d + 4) →
                  ∀ (r : ℕ),
                    3 ≤ r →
                      r ≤ d →
                        |E9Elimination.W (fun ω => ↑((E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω - 4) / 8))
                                0| ≤
                            2 ^ (2 * d - r) →
                          ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                            E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIb_d4_r2 :
    ∀ (g : E9Elimination.Vec 8 → ZMod 2) (σ : ZMod 2),
      (∀ (ω : E9Elimination.Vec 8),
          E9Elimination.W g ω = E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω - 2 * E9Elimination.sgn σ) →
        (∀ (ω : E9Elimination.Vec 8), 8 ∣ E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω - 4) →
          E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) 0 = 4 →
            (∀ (ω : E9Elimination.Vec 8), |E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω| ≤ 20) →
              (∀ (z : E9Elimination.Vec 8),
                  |E9Elimination.W (fun ω => ↑((E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω - 4) / 8)) z| ≤
                    64) →
                ∀ (w : E9Elimination.Vec 8 → ℝ),
                  E9Elimination.InPolytope 4 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIb_complete :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2) (x₀ : E9Elimination.Vec (2 * d)),
          (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω - 4) →
            |E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) 0| = 4 →
              (∀ (ω : E9Elimination.Vec (2 * d)),
                  |E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω| ≤ 2 ^ d + 4) →
                ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                  E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIa_d_ge_5 :
    ∀ {d : ℕ},
      5 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2),
          (fun z => g z + if z = 0 then 1 else 0) 0 = 0 →
            (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω) →
              |E9Elimination.W g 0| = 2 ∨ |E9Elimination.W g 0| = 6 →
                (∀ (ω : E9Elimination.Vec (2 * d)), |E9Elimination.W g ω| ≤ 2 ^ d + 6) →
                  ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                    E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIa_d4 :
    ∀ (g : E9Elimination.Vec 8 → ZMod 2),
      (fun z => g z + if z = 0 then 1 else 0) 0 = 0 →
        (∀ (ω : E9Elimination.Vec 8), 8 ∣ E9Elimination.W (fun z => g z + if z = 0 then 1 else 0) ω) →
          |E9Elimination.W g 0| = 2 ∨ |E9Elimination.W g 0| = 6 →
            (∀ (ω : E9Elimination.Vec 8), |E9Elimination.W g ω| ≤ 22) →
              ∀ (w : E9Elimination.Vec 8 → ℝ),
                E9Elimination.InPolytope 4 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

theorem E2nMinus3.e2n_minus_3_class_IIa_complete :
    ∀ {d : ℕ},
      4 ≤ d →
        ∀ (g : E9Elimination.Vec (2 * d) → ZMod 2) (x₀ : E9Elimination.Vec (2 * d)),
          (∀ (ω : E9Elimination.Vec (2 * d)), 8 ∣ E9Elimination.W (fun z => g z + if z = x₀ then 1 else 0) ω) →
            |E9Elimination.W g 0| = 2 ∨ |E9Elimination.W g 0| = 6 →
              (∀ (ω : E9Elimination.Vec (2 * d)), |E9Elimination.W g ω| ≤ 2 ^ d + 6) →
                ∀ (w : E9Elimination.Vec (2 * d) → ℝ),
                  E9Elimination.InPolytope d 8 8 w → E9Elimination.HasSign g w → 448 < ∑ z, (8 ^ 2 - w z ^ 2) := by
  sorry

end