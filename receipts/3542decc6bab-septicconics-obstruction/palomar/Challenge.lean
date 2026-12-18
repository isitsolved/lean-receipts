module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3542decc6bab; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Gram.D
--   Gram.Q
--   Gram.Y
--   Gram.perp
--   Gram.norm
--   Gram.Chart
--   Singer.Orbit585
--   Singer.word
--   Singer.G1
--   Singer.W1
--   Singer.G2
--   Singer.W2
--   Elations.reflection
--   Elations.G1
--   Elations.u1
--   Elations.G2
--   Elations.u2
--   Elations.independent
--   Elations.F1
--   Elations.F2
--   Elations.cert
--   Elations.A1
--   Elations.A2

theorem SeptOrder.obstruction :
    ∀ (s : List Nat),
      s.length ≤ 4 →
        1 ∈ s →
          (∀ (i : Nat), i ∈ s → 8 * i % 73 ∈ s) →
            ((∀ (i : Nat), i ∈ s → (73 - i) % 73 ∈ s) ∨ ∀ (i : Nat), i ∈ s → 2 * i % 73 ∈ s) → False := by
  sorry

theorem Gram.line :
    ∀ {K : Type} [inst : Lean.Grind.Field K] (a b c w t : K),
      Gram.D (1 + t * a) (1 + t * b) (1 + t * c) = 7 * (t * w) ^ 2 ↔ t = 0 ∨ 2 * a * b * c * t = 7 * w ^ 2 - Gram.Q a b c := by
  sorry

theorem Gram.isotropic :
    ∀ {K : Type} [inst : Lean.Grind.Field K] (x y z r δ : K),
      Gram.D x y z = 7 * r ^ 2 →
        δ ^ 2 = -7 →
          x ^ 2 ≠ 1 →
            have u := Gram.Y₀ x y z r δ;
            have v := Gram.Y₁ x y z r δ;
            have s := Gram.Y₂ x;
            Gram.perp x z u v s = 0 ∧ Gram.norm x y z u v s = 0 ∧ s ≠ 0 := by
  sorry

theorem Gram.chartIff :
    ∀ (x y z r a b c : Rat),
      r ≠ 0 → (Gram.Chart x y z r a b c ↔ Gram.D x y z = 7 * r ^ 2 ∧ a = (x - 1) / r ∧ b = (y - 1) / r ∧ c = (z - 1) / r) := by
  sorry

theorem Singer.certificate :
    Singer.Orbit585 (Singer.word Singer.G1 Singer.W1) 2 ∧
      Singer.Orbit585 (Singer.word Singer.G2 Singer.W2) 5 := by
  sorry

theorem Elations.centres :
    Elations.reflection Elations.G1[0]! Elations.u1 [0, 0, 6, 6] 2 = true ∧
      Elations.reflection Elations.G2[0]! Elations.u2 [0, 0, 2, 2] 5 = true := by
  sorry

theorem Elations.forms :
    Elations.independent Elations.F1 [4, 4, 1, 2, 4, 1, 0, 0, 7] = true ∧
      Elations.independent Elations.F2 [5, 0, 5, 4, 1, 6, 2, 0, 7] = true := by
  sorry

theorem Elations.plusFirst :
    Elations.cert Elations.G1 Elations.A1 Elations.u1 1 211 Elations.F1[0]! = true := by
  sorry

theorem Elations.plusSecond :
    Elations.cert Elations.G1 Elations.A1 Elations.u1 2 7 Elations.F1[1]! = true := by
  sorry

theorem Elations.plusThird :
    Elations.cert Elations.G1 Elations.A1 Elations.u1 3 29 Elations.F1[2]! = true := by
  sorry

theorem Elations.minusFirst :
    Elations.cert Elations.G2 Elations.A2 Elations.u2 1 293 Elations.F2[0]! = true := by
  sorry

theorem Elations.minusSecond :
    Elations.cert Elations.G2 Elations.A2 Elations.u2 2 518 Elations.F2[1]! = true := by
  sorry

theorem Elations.minusThird :
    Elations.cert Elations.G2 Elations.A2 Elations.u2 3 281 Elations.F2[2]! = true := by
  sorry

end