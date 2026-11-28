module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 2349733a3308; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Research.PvsNP.Tau.tau_real_5C :
    ∀ (k : ℕ),
      1 ≤ k → ∃ P, P.evalPoly ≠ 0 ∧ ∃ S, S.card = 8 * 7 ^ (k - 1) ∧ ∀ r ∈ S, (Polynomial.aeval r) P.evalPoly = 0 := by
  sorry

theorem Research.PvsNP.Tau.tau_real_5C_beats_chebyshev :
    ∀ (k : ℕ),
      5 ≤ k → ∃ P, P.evalPoly ≠ 0 ∧ ∃ S, 2 ^ ((5 * k + 4) / 2) < S.card ∧ ∀ r ∈ S, (Polynomial.aeval r) P.evalPoly = 0 := by
  sorry

theorem Research.PvsNP.Tau.tau_padic2_cubic :
    ∀ (k : ℕ),
      2 ≤ k → ∃ P, P.evalPoly ≠ 0 ∧ ∃ S, S.card = 3 ^ k ∧ ∀ r ∈ S, (Polynomial.aeval r) P.evalPoly = 0 := by
  sorry

theorem Research.PvsNP.Tau.tau_padic_fermat :
    ∀ (p m : ℕ) [inst : Fact (Nat.Prime p)],
      1 ≤ m →
        p = 2 ^ m + 1 →
          ∀ (k : ℕ), 1 ≤ k → ∃ P, P.evalPoly ≠ 0 ∧ ∃ S, S.card = (p - 1) ^ k ∧ ∀ r ∈ S, (Polynomial.aeval r) P.evalPoly = 0 := by
  sorry

theorem Research.PvsNP.Tau.tau_padic_rate_arbitrarily_close_to_one :
    ∀ (ε : ℝ),
      0 < ε →
        ∃ p,
          ∃ (x : Fact (Nat.Prime p)),
            ∃ τ_step C,
              0 < τ_step ∧
                1 - ε < Real.logb 2 (↑p - 1) / ↑τ_step ∧
                  ∀ (k : ℕ),
                    1 ≤ k → ∃ P, P.evalPoly ≠ 0 ∧ ∃ S, S.card = (p - 1) ^ k ∧ ∀ r ∈ S, (Polynomial.aeval r) P.evalPoly = 0 := by
  sorry

end