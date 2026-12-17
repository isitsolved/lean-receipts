module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8a47cf892d3c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem SubsetSums153.no_separated_tuple_in_152_153 :
    (∀ (a : Fin 9 → ℕ),
        (∀ (i : Fin 9), 0 < a i) → (∀ (i : Fin 9), a i ≤ 152) → ∃ S T, S ≠ T ∧ S.sum a = T.sum a) →
      ∀ (x : Fin 9 → ℝ),
        (∀ (i : Fin 9), 0 < x i) →
          StrictMono x → (∀ (S T : Finset (Fin 9)), S ≠ T → |S.sum x - T.sum x| ≥ 1) → 152 ≤ x 8 → 153 ≤ x 8 := by
  sorry

theorem SubsetSums153.f_R9_ge_153 :
    (∀ (a : Fin 9 → ℕ),
        (∀ (i : Fin 9), 0 < a i) → (∀ (i : Fin 9), a i ≤ 152) → ∃ S T, S ≠ T ∧ S.sum a = T.sum a) →
      (∀ (x : Fin 9 → ℝ),
          (∀ (i : Fin 9), 0 < x i) →
            StrictMono x → (∀ (S T : Finset (Fin 9)), S ≠ T → |S.sum x - T.sum x| ≥ 1) → 152 ≤ x 8) →
        ∀ (x : Fin 9 → ℝ),
          (∀ (i : Fin 9), 0 < x i) → StrictMono x → (∀ (S T : Finset (Fin 9)), S ≠ T → |S.sum x - T.sum x| ≥ 1) → 153 ≤ x 8 := by
  sorry

end