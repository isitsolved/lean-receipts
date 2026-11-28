module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt bf489be0b160; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Research.PvsNP.Tau.zMaxGe
--   Research.PvsNP.Tau.SLP
--   Research.PvsNP.Tau.intRootCount

theorem Research.PvsNP.Tau.tau_karatsuba_growth :
    ∀ (k : ℕ), 1 ≤ k → Research.PvsNP.Tau.zMaxGe (50 * 3 ^ k) (2 * 4 ^ k + 1) := by
  sorry

theorem Research.PvsNP.Tau.tau_refutes_linear :
    ¬∃ a,
        ∀ (τ : ℕ) (P : Research.PvsNP.Tau.SLP τ), P.evalPoly ≠ 0 → Research.PvsNP.Tau.intRootCount P.evalPoly ≤ a * (τ + 1) := by
  sorry

theorem Research.PvsNP.Tau.tau_subquadratic_growth :
    ∀ (k : ℕ),
      2 ≤ k → Research.PvsNP.Tau.zMaxGe (2000 * k * (Nat.log 2 k + 1) * 2 ^ k) (2 * 4 ^ k + 1) := by
  sorry

theorem Research.PvsNP.Tau.tau_refutes_subquadratic :
    ∀ c < 2,
      ¬∃ a,
          ∀ (τ : ℕ) (P : Research.PvsNP.Tau.SLP τ),
            P.evalPoly ≠ 0 → ↑(Research.PvsNP.Tau.intRootCount P.evalPoly) ≤ a * (↑τ + 1) ^ c := by
  sorry

theorem Research.PvsNP.Tau.tau_crossover_1884_2049 :
    Research.PvsNP.Tau.zMaxGe 1884 2049 := by
  sorry

theorem Research.PvsNP.Tau.tau_exists_roots_gt_gates :
    ∃ τ r, τ < r ∧ Research.PvsNP.Tau.zMaxGe τ r := by
  sorry

theorem Research.PvsNP.Tau.tau_padic_two_pow :
    ∀ (k : ℕ),
      2 ≤ k → ∃ P, P.evalPoly ≠ 0 ∧ ∃ S, S.card = 2 ^ k ∧ ∀ r ∈ S, (Polynomial.aeval r) P.evalPoly = 0 := by
  sorry

end