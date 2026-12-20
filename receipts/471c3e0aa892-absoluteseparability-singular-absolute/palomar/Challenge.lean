module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 471c3e0aa892; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem AbsoluteSeparability.singular_absolute :
    ∀ {m n : Type} [inst : Fintype m] [inst_1 : Fintype n]
      [inst_2 : DecidableEq m] [inst_3 : DecidableEq n] {X : E19.Joint m n}, E19.APPT X → Matrix.det X = 0 → E19.ASep X := by
  sorry

theorem AbsoluteSeparability.rank_two_endpoint :
    ∀ {P : E19.Joint E19.Three E19.Three},
      Matrix.IsHermitian P →
        P * P = P →
          Matrix.rank P = 2 →
            ∀ {t : ℝ},
              0 ≤ t →
                have ρ := (9 + 2 * t)⁻¹ • (1 + t • P);
                Matrix.PosSemidef ρ ∧ Matrix.trace ρ = 1 ∧ (E19.APPT ρ ↔ E19.ASep ρ) ∧ (E19.ASep ρ ↔ t ≤ √2) := by
  sorry

end