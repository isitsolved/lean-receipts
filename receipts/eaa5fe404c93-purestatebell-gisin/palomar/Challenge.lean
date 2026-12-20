module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt eaa5fe404c93; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem PureStateBell.gisin :
    ∀ {m n : ℕ} (ψ : Fin m × Fin n → ℂ),
      (Matrix.vecMulVec ψ (star ψ)).trace = 1 →
        ¬Theory.Locc.Separable (Matrix.vecMulVec ψ (star ψ)) →
          ∃ E F,
            (∀ (x : Fin 2), UnsolvedTargets.povm (E x)) ∧
              (∀ (y : Fin 2), UnsolvedTargets.povm (F y)) ∧
                (∀ (x a : Fin 2), IsStarProjection (E x a)) ∧
                  (∀ (y b : Fin 2), IsStarProjection (F y b)) ∧
                    ¬UnsolvedTargets.localTable fun x y a b =>
                        (UnsolvedTargets.copies (Matrix.vecMulVec ψ (star ψ)) 1 *
                              Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (E x a) (F y b)).trace.re := by
  sorry

theorem PureStateBell.manyCopyNonlocality_pure :
    ∀ (m n : ℕ) (ρ : UnsolvedTargets.Mat (Fin m × Fin n)),
      UnsolvedTargets.density ρ →
        ¬Theory.Locc.Separable ρ →
          (∃ ψ, ρ = Matrix.vecMulVec ψ (star ψ)) →
            ∃ k X Y A B,
              0 < k ∧
                0 < X ∧
                  0 < Y ∧
                    ∃ E F,
                      (∀ (x : Fin X), UnsolvedTargets.povm (E x)) ∧
                        (∀ (y : Fin Y), UnsolvedTargets.povm (F y)) ∧
                          ¬UnsolvedTargets.localTable fun x y a b =>
                              (UnsolvedTargets.copies ρ k *
                                    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (E x a) (F y b)).trace.re := by
  sorry

theorem PureStateBell.manyCopyNonlocality_of_mixed :
    (∀ (m n : ℕ) (ρ : UnsolvedTargets.Mat (Fin m × Fin n)),
        UnsolvedTargets.density ρ →
          ¬Theory.Locc.Separable ρ →
            (¬∃ ψ, ρ = Matrix.vecMulVec ψ (star ψ)) →
              ∃ k X Y A B,
                0 < k ∧
                  0 < X ∧
                    0 < Y ∧
                      ∃ E F,
                        (∀ (x : Fin X), UnsolvedTargets.povm (E x)) ∧
                          (∀ (y : Fin Y), UnsolvedTargets.povm (F y)) ∧
                            ¬UnsolvedTargets.localTable fun x y a b =>
                                (UnsolvedTargets.copies ρ k *
                                      Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (E x a) (F y b)).trace.re) →
      UnsolvedTargets.manyCopyNonlocality := by
  sorry

end