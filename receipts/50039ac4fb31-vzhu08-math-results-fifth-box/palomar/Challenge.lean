module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 50039ac4fb31; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem LucasValues.fifth_box :
    ∀ (T k : ℕ),
      k ^ 5 * (10 ^ 5) ^ 32 * 5 ≤ T →
        have vals :=
          (Finset.Icc 1 T).biUnion fun p => Finset.image (fun b => p ^ 4 + 3 * p ^ 2 * b + b ^ 2) (Finset.Icc 1 (T ^ 2));
        vals ⊆ Finset.Icc 1 (5 * T ^ 4) ∧ k * T ^ 3 ≤ k * vals.card + T ^ 3 := by
  sorry

end