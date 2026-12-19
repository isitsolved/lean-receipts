module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 67d9ccc52fda; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   A50.Achievable
--   A50.Five.circuit.layers.length
--   A50.countCX
--   A50.Five.circuit
--   A50.Five.circuit.layers
--   A50.Six.circuit.layers.length
--   A50.Six.circuit
--   A50.Six.circuit.layers

theorem A50.bounds :
    ∀ (d : Nat),
      (d < 5 → ∀ (b : Nat), ¬A50.Achievable d b) ∧
        (5 ≤ d → A50.Achievable d (if d = 5 then 44 else 43)) ∧ ∀ (b : Nat), A50.Achievable d b → 37 ≤ b := by
  sorry

theorem A50.Five.witness :
    A50.Five.circuit.layers.length = 5 ∧
      A50.countCX A50.Five.circuit = 44 ∧
        (∀ (l : Golay.Layer), l ∈ A50.Five.circuit.layers → l.valid) ∧ Golay.exactRay (Golay.output A50.Five.circuit) := by
  sorry

theorem A50.Six.witness :
    A50.Six.circuit.layers.length = 6 ∧
      A50.countCX A50.Six.circuit = 43 ∧
        (∀ (l : Golay.Layer), l ∈ A50.Six.circuit.layers → l.valid) ∧ Golay.exactRay (Golay.output A50.Six.circuit) := by
  sorry

theorem A50.count_lower :
    ∀ (c : Golay.Circuit),
      (∀ (l : Golay.Layer), l ∈ c.layers → l.valid) → Golay.exactRay (Golay.output c) → 37 ≤ A50.countCX c := by
  sorry

theorem Bound.lower37 :
    ∀ (c : Golay.Circuit),
      (∀ (l : Golay.Layer), l ∈ c.layers → l.valid) →
        Golay.exactRay (Golay.output c) → 37 ≤ (List.map (fun l => l.gates.length) c.layers).sum := by
  sorry

end