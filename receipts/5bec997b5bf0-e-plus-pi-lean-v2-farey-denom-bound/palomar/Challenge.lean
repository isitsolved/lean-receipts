module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5bec997b5bf0; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem farey_denom_bound :
    ∀ {a b c d p q : ℤ}, 0 < b → 0 < d → b * c - a * d = 1 → a * q < p * b → p * d < c * q → b + d ≤ q := by
  sorry

theorem e_add_pi_lower :
    159664 / 27247 < Real.exp 1 + Real.pi := by
  sorry

theorem e_add_pi_upper :
    Real.exp 1 + Real.pi < 59759 / 10198 := by
  sorry

theorem e_add_pi_denom_bound :
    ∀ (p q : ℤ), 0 < q → Real.exp 1 + Real.pi = ↑p / ↑q → 37445 ≤ q := by
  sorry

theorem e_add_pi_ne_small_fraction :
    ∀ (p q : ℤ), 0 < q → q < 37445 → Real.exp 1 + Real.pi ≠ ↑p / ↑q := by
  sorry

theorem eleven_e_add_pi_den_bound :
    ∀ (A D : ℤ), 0 < D → 11 * (Real.exp 1 + Real.pi) = ↑A / ↑D → 3405 ≤ D := by
  sorry

end