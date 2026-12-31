module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt b086e793f8d6; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem NonnegativeControl.impulse_bounds :
    ∀ (n : ℕ),
      0 < n →
        ∀ (A : Matrix (Fin n) (Fin n) ℝ),
          have flow := fun s i j => ∑' (k : ℕ), s ^ k * (A ^ k) i j / ↑k.factorial;
          have E := fun s => Matrix.of (flow s);
          have eigen := fun z => ∃ v, v ≠ 0 ∧ ∀ (i : Fin n), ∑ j, ↑(A i j) * v j = z * v i;
          have Ω := sSup {b | ∃ z, eigen z ∧ b = |z.im|};
          have W₀ := sSup {b | b = 0 ∨ 0 < b ∧ ∃ a, eigen ↑a ∧ eigen (↑a + ↑b * Complex.I)};
          have periodic := ∃ P, 0 < P ∧ E P = 1;
          have bounded := fun S μ =>
            ∃ g,
              Measurable g ∧
                (∃ M, ∀ (s : ℝ), 0 ≤ g s ∧ g s ≤ M) ∧
                  μ = (MeasureTheory.volume.restrict (Set.Icc 0 S)).withDensity fun s => ENNReal.ofReal (g s);
          ∃ W C,
            (periodic ∧ W = 0 ∨ ¬periodic ∧ W = W₀) ∧
              0 ≤ C ∧
                ∀ (B : Fin n → ℝ),
                  (LinearIndependent ℝ fun j => (A ^ ↑j).mulVec B) →
                    let V := Fin n → ℝ;
                    have curve := fun s => (E s).mulVec B;
                    have feasible := fun x y S μ =>
                      0 ≤ S ∧
                        MeasureTheory.IsFiniteMeasure μ ∧
                          μ (Set.Icc 0 S)ᶜ = 0 ∧ ∀ (i : Fin n), y i = (E S).mulVec x i + ∫ (s : ℝ), curve s i ∂μ;
                    have times := fun x y => {S | ∃ μ, feasible x y S μ};
                    have ordinary := fun x y => {S | ∃ μ, feasible x y S μ ∧ bounded S μ};
                    have covers := fun x y T D =>
                      ↑D ⊆ Set.Icc 0 T ∧ ∀ (μ : MeasureTheory.Measure ℝ), feasible x y T μ → μ (↑D)ᶜ = 0;
                    (∀ (x y : V) (T : ℝ),
                        0 < T →
                          T ∈ times x y →
                            IsGLB (times x y) T ∨ IsGLB (ordinary x y) T →
                              ∃ D,
                                covers x y T D ∧
                                  2 * ↑D.card ≤ ↑n + 1 + Ω * T / Real.pi ∧ ↑D.card ≤ W * T / (2 * Real.pi) + C) ∧
                      (0 < W →
                        ∀ (T : ℝ),
                          0 < T →
                            ∃ x y D,
                              IsGLB (times x y) T ∧
                                IsGLB (ordinary x y) T ∧
                                  (A.det ≠ 0 → A.mulVec y + B = 0) ∧
                                    covers x y T D ∧
                                      ↑D.card - 1 ≤ W * T / (2 * Real.pi) ∧
                                        W * T / (2 * Real.pi) < ↑D.card ∧
                                          (∃ μ, feasible x y T μ ∧ ∀ s ∈ D, 0 < μ {s}) ∧
                                            have F :=
                                              {w | (∀ (s : ↥D), 0 ≤ w s) ∧ y = (E T).mulVec x + ∑ s, w s • curve ↑s};
                                            have V₀ := Submodule.span ℝ {w | ∃ u ∈ F, ∃ v ∈ F, w = u - v};
                                            D.card ≤ n + Module.finrank ℝ ↥V₀) := by
  sorry

end