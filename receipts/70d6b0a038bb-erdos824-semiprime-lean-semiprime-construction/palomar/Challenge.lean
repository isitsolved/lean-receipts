module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 70d6b0a038bb; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos824Primitive.Primitive

theorem Erdos824Primitive.semiprime_construction :
    ∀ {q r p t n : ℕ},
      Nat.Prime q →
        Nat.Prime r →
          Nat.Prime p →
            Nat.Prime t →
              q < r →
                r < p →
                  p < t →
                    1 < n →
                      p + 1 = (q + 1) * n →
                        t + 1 = (r + 1) * n →
                          q * t < r * p ∧
                            Erdos824Primitive.Primitive (q * t, r * p) ∧ Squarefree (q * t) ∧ Squarefree (r * p) := by
  sorry

theorem Erdos824Primitive.semiprime_gap :
    ∀ {q r p t n : ℕ},
      q ≤ r → 1 ≤ n → p + 1 = (q + 1) * n → t + 1 = (r + 1) * n → r * p - q * t = (r - q) * (n - 1) := by
  sorry

theorem Erdos824Primitive.semiprime_parameters_unique :
    ∀ {q r p t n q' r' p' t' n' : ℕ},
      Nat.Prime q →
        Nat.Prime r →
          Nat.Prime p →
            Nat.Prime t →
              Nat.Prime q' →
                Nat.Prime r' →
                  Nat.Prime p' →
                    Nat.Prime t' →
                      q < t →
                        r < p →
                          q' < t' →
                            r' < p' →
                              t + 1 = (r + 1) * n →
                                t' + 1 = (r' + 1) * n' → q * t = q' * t' → r * p = r' * p' → q = q' ∧ r = r' ∧ n = n' := by
  sorry

theorem Erdos824Primitive.row_collision_bound :
    ∀ {ι : Type u_1} (S : Finset ι) (d : ι → ℕ),
      2 * ↑S.card ≤ ∑ i ∈ S, ↑(d i) → (∑ i ∈ S, ↑(d i)) ^ 2 ≤ 4 * ↑S.card * ∑ i ∈ S, ↑(d i) * (↑(d i) - 1) / 2 := by
  sorry

end