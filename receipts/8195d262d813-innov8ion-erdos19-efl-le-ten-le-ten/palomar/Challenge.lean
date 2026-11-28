module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 8195d262d813; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Erdos19.erdos_19.variants.le_ten :
    ∀ (V : Type) (n : ℕ) (C : Erdos19.EFLConfig V n),
      n ≤ 10 → C.graph.chromaticNumber = ↑n := by
  sorry

theorem Erdos19.erdos_19.variants.lt_ten :
    ∀ (V : Type) (n : ℕ) (C : Erdos19.EFLConfig V n),
      n < 10 → C.graph.chromaticNumber = ↑n := by
  sorry

end