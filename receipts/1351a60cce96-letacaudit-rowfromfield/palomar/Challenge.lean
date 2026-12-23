module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 1351a60cce96; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   DiceAudit.Row
--   DiceAudit.rows
--   DiceAudit.rows.length
--   DiceAudit.Test
--   DiceAudit.left0
--   DiceAudit.middle0
--   DiceAudit.right0
--   DiceAudit.left1
--   DiceAudit.middle1
--   DiceAudit.right1
--   DiceAudit.left2
--   DiceAudit.middle2
--   DiceAudit.right2
--   DiceAudit.left3
--   DiceAudit.middle3
--   DiceAudit.right3
--   DiceAudit.forced
--   DiceAudit.mix

theorem DiceAudit.rowFromField :
    ∀ {K : Type} [inst : CommRing K] (a : K),
      a ^ 3 + a = 1 →
        (∀ (x y w : ℤ), ↑x + ↑y * a + ↑w * a ^ 2 = 0 → x = 0 ∧ y = 0 ∧ w = 0) →
          ∀ (z : DiceAudit.Row),
            0 ≤ z.o ∧ 0 ≤ z.j ∧ 0 ≤ z.r ∧ 0 ≤ z.h ∧ 0 ≤ z.s ∧ 0 ≤ z.i ∧ 0 ≤ z.k ∧ 0 ≤ z.l ∧ 0 ≤ z.g ∧ 0 ≤ z.p →
              ↑z.o + ↑z.j * (1 - a) + ↑z.r * (a ^ 2 - 1 + a) + ↑z.h * (1 - 2 * a ^ 2) + ↑z.s * (2 * a ^ 2 - a) + ↑z.i * a +
                          ↑z.k * a * (1 - a) +
                        ↑z.l * a * (a ^ 2 - 1 + a) +
                      ↑z.g * a * (1 - 2 * a ^ 2) +
                    ↑z.p * a * (2 * a ^ 2 - a) =
                  1 →
                z ∈ DiceAudit.rows := by
  sorry

theorem DiceAudit.rowComplete :
    ∀ (z : DiceAudit.Row), z.Valid → z ∈ DiceAudit.rows := by
  sorry

theorem DiceAudit.rowSound :
    ∀ z ∈ DiceAudit.rows, z.Valid := by
  sorry

theorem DiceAudit.rowCount :
    DiceAudit.rows.length = 123 := by
  sorry

theorem DiceAudit.interval0 :
    (DiceAudit.Test DiceAudit.left0 && DiceAudit.Test DiceAudit.middle0 &&
        DiceAudit.Test DiceAudit.right0) =
      true := by
  sorry

theorem DiceAudit.interval1 :
    (DiceAudit.Test DiceAudit.left1 && DiceAudit.Test DiceAudit.middle1 &&
        DiceAudit.Test DiceAudit.right1) =
      true := by
  sorry

theorem DiceAudit.interval2 :
    (DiceAudit.Test DiceAudit.left2 && DiceAudit.Test DiceAudit.middle2 &&
        DiceAudit.Test DiceAudit.right2) =
      true := by
  sorry

theorem DiceAudit.interval3 :
    (DiceAudit.Test DiceAudit.left3 && DiceAudit.Test DiceAudit.middle3 &&
        DiceAudit.Test DiceAudit.right3) =
      true := by
  sorry

theorem DiceAudit.testSound :
    ∀ {v : DiceAudit.Row → ℤ},
      DiceAudit.Test v = true → (∀ (z : DiceAudit.Row), z.Valid → v z ≤ 0) ∧ v DiceAudit.forced < 0 := by
  sorry

theorem DiceAudit.scoreExclusion :
    ∀ {ι : Type} (s : Finset ι) (z : ι → DiceAudit.Row) (x y : ℤ),
      0 ≤ x →
        0 ≤ y →
          0 < x + y →
            ∀ (L M R : DiceAudit.Row → ℤ),
              DiceAudit.Test L = true →
                DiceAudit.Test M = true →
                  DiceAudit.Test R = true →
                    (∀ i ∈ s, (z i).Valid) →
                      (∃ i ∈ s, z i = DiceAudit.forced) →
                        0 ≤ ∑ i ∈ s, DiceAudit.mix x y (L (z i)) (M (z i)) (R (z i)) → False := by
  sorry

theorem DiceAudit.formalInverse :
    ∀ {K : Type} [inst : CommRing K] (a t : K),
      a ^ 3 + a = 1 → (1 + a * t) * (1 - a * t + (1 + a ^ 2) * t ^ 2) = 1 + t ^ 2 + t ^ 3 := by
  sorry

theorem DiceAudit.crossing :
    ∀ (x y u v : ℤ), x - u = y - v ↔ x + v = y + u := by
  sorry

theorem DiceAudit.cubicTrace :
    ∀ (tr b n i : ℤ),
      tr = 0 ∨ tr = 1 → 1 ≤ n → n ≤ b - tr → 0 ≤ i → b + i * tr = 0 ∨ b + i * tr = 1 → tr = 0 ∧ b = 1 ∧ n = 1 := by
  sorry

theorem DiceAudit.interpolation :
    ∀ (x y l r a b c d : ℤ),
      DiceAudit.mix x y (10 * l + a) (10 * (l + r) + b + c) (10 * r + d) =
        10 * (x + y) * (x * l + y * r) + x * (x * a + y * b) + y * (x * c + y * d) := by
  sorry

theorem DiceAudit.energyContradiction :
    ∀ {K : Type} [inst : CommRing K] [inst_1 : LinearOrder K] [IsStrictOrderedRing K]
      {ι : Type} (s : Finset ι) (w r l : ι → K) (N : K),
      ∑ i ∈ s, w i = N →
        ∑ i ∈ s, r i = N →
          ∑ i ∈ s, l i = N → (∀ i ∈ s, 25 * l i ≤ 18 * w i + 7 * r i) → (∃ i ∈ s, 25 * l i < 18 * w i + 7 * r i) → False := by
  sorry

theorem DiceAudit.latticeSplit :
    ∀ {ι : Type} [inst : DecidableEq ι] (F : (ι → ℕ) → ℤ) (m : ι → ℕ) (E : Finset ι) (j : ι),
      (∀ (y : ι → ℕ), (∀ i ∉ E.erase j, y i = 0) → 0 ≤ F fun i => m i + y i) →
        (∀ (y : ι → ℕ), (∀ i ∉ E, y i = 0) → 0 ≤ F fun i => (m i + if i = j then 1 else 0) + y i) →
          ∀ (y : ι → ℕ), (∀ i ∉ E, y i = 0) → 0 ≤ F fun i => m i + y i := by
  sorry

end