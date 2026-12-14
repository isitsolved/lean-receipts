module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 633ca9b7d4e6; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   QFive.Op
--   QFive.Bit
--   QFive.Outs
--   QFive.factorMarginal
--   QFive.dSplit
--   QFive.wordReference
--   QFive.wordReduced
--   QFive.eraseSite
--   QFive.Words
--   QFive.wordNegativity

theorem QFive.spectral_sharing_finite :
    ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (D : I → Type)
      [inst_2 : (i : I) → Fintype (D i)] [inst_3 : (i : I) → DecidableEq (D i)] [∀ (i : I), Nonempty (D i)]
      (ρ : QFive.Op (QFive.Bit × QFive.Outs D)),
      Matrix.PosSemidef ρ →
        QFive.factorMarginal (Equiv.refl (QFive.Bit × QFive.Outs D)) ρ = 2⁻¹ • 1 →
          ∀ (q : I → ℝ),
            (∀ (i : I), IsGreatest (spectrum ℝ (QFive.factorMarginal (QFive.dSplit D i) ρ)) (q i)) →
              ∑ i, max (2 * q i - 1) 0 ≤ 1 ∧ 2 * ∑ i, q i ≤ ↑(Fintype.card I) + 1 := by
  sorry

theorem QFive.quantum_five_exact :
    IsGreatest
      {x |
        ∃ ρ q,
          Matrix.PosSemidef ρ ∧
            Matrix.trace ρ = 1 ∧
              QFive.wordReference ρ = 2⁻¹ • 1 ∧
                (∀ (i : Fin 4), IsGreatest (spectrum ℝ (QFive.wordReduced i ρ)) (q i)) ∧ ∑ i, q i = x}
      (5 / 2) := by
  sorry

theorem QFive.erasure_operator_norm_bounds :
    ∀ {I E : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : Fintype E]
      [inst_3 : DecidableEq E] (P : QFive.Op ((I → QFive.Bit) × E)),
      Matrix.IsHermitian P →
        P * P = P →
          Matrix.rank P = 2 →
            ∑ i, max (‖Matrix.toEuclideanCLM (QFive.eraseSite i P)‖ - 1) 0 ≤ 1 ∧
              ∑ i, ‖Matrix.toEuclideanCLM (QFive.eraseSite i P)‖ ≤ ↑(Fintype.card I) + 1 := by
  sorry

theorem QFive.weighted_erasure :
    ∀ {I E : Type} [inst : DecidableEq I] [inst_1 : Fintype I] [inst_2 : Fintype E]
      [inst_3 : DecidableEq E] (P : QFive.Op ((I → QFive.Bit) × E)),
      Matrix.IsHermitian P →
        P * P = P →
          Matrix.rank P = 2 →
            ∀ (a : I → ℝ) (A : ℝ),
              (∀ (i : I), 0 ≤ a i) → (∀ (i : I), a i ≤ A) → 0 ≤ A → ∑ i, a i * ‖QFive.eraseSite i P‖ ≤ ∑ i, a i + A := by
  sorry

theorem QFive.biased_spectral_sharing :
    ∀ {I E : Type} [inst : Fintype I] [inst_1 : DecidableEq I] [inst_2 : Fintype E]
      [DecidableEq E] (ρ : QFive.Op (QFive.Words I E)),
      Matrix.PosSemidef ρ →
        Matrix.trace ρ = 1 →
          ∀ (p : ℝ),
            IsGreatest (spectrum ℝ (QFive.wordReference ρ)) p →
              ∀ (ℓ : I → ℝ),
                (∀ (i : I), IsGreatest (spectrum ℝ (QFive.wordReduced i ρ)) (ℓ i)) →
                  ∑ i, max (ℓ i - p) 0 ≤ 1 - p ∧ ∑ i, ℓ i ≤ ↑(Fintype.card I) * p + (1 - p) := by
  sorry

theorem QFive.negativity_exact :
    ∀ {I : Type} [inst : Fintype I] [inst_1 : DecidableEq I] (j : I),
      IsGreatest
        {x |
          ∃ ρ,
            ∃ (hp : Matrix.PosSemidef ρ),
              Matrix.trace ρ = 1 ∧ QFive.wordReference ρ = 2⁻¹ • 1 ∧ ∑ i, QFive.wordNegativity hp i = x}
        (1 / 2) := by
  sorry

end