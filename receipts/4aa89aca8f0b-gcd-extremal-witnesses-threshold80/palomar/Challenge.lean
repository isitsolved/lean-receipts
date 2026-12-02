module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 4aa89aca8f0b; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   GcdThresholds.w80.length
--   GcdThresholds.w80.Nodup
--   GcdThresholds.w80
--   GcdThresholds.w96.length
--   GcdThresholds.w96.Nodup
--   GcdThresholds.w96
--   GcdThresholds.w108.length
--   GcdThresholds.w108.Nodup
--   GcdThresholds.w108
--   GcdThresholds.w125.length
--   GcdThresholds.w125.Nodup
--   GcdThresholds.w125
--   GcdThresholds.w147.length
--   GcdThresholds.w147.Nodup
--   GcdThresholds.w147
--   GcdThresholds.w160.length
--   GcdThresholds.w160.Nodup
--   GcdThresholds.w160
--   GcdThresholds.w192.length
--   GcdThresholds.w192.Nodup
--   GcdThresholds.w192

theorem GcdThresholds.threshold80 :
    GcdThresholds.w80.length = 13 ∧
      GcdThresholds.w80.Nodup ∧
        (∀ (a : Nat), a ∈ GcdThresholds.w80 → 1 ≤ a ∧ a ≤ 80) ∧
          ∀ (a : Nat),
            a ∈ GcdThresholds.w80 →
              ∀ (b : Nat),
                b ∈ GcdThresholds.w80 →
                  ∀ (c : Nat), c ∈ GcdThresholds.w80 → a < b → b < c → ¬(a.gcd b = a.gcd c ∧ a.gcd b = b.gcd c) := by
  sorry

theorem GcdThresholds.threshold96 :
    GcdThresholds.w96.length = 14 ∧
      GcdThresholds.w96.Nodup ∧
        (∀ (a : Nat), a ∈ GcdThresholds.w96 → 1 ≤ a ∧ a ≤ 96) ∧
          ∀ (a : Nat),
            a ∈ GcdThresholds.w96 →
              ∀ (b : Nat),
                b ∈ GcdThresholds.w96 →
                  ∀ (c : Nat), c ∈ GcdThresholds.w96 → a < b → b < c → ¬(a.gcd b = a.gcd c ∧ a.gcd b = b.gcd c) := by
  sorry

theorem GcdThresholds.threshold108 :
    GcdThresholds.w108.length = 15 ∧
      GcdThresholds.w108.Nodup ∧
        (∀ (a : Nat), a ∈ GcdThresholds.w108 → 1 ≤ a ∧ a ≤ 108) ∧
          ∀ (a : Nat),
            a ∈ GcdThresholds.w108 →
              ∀ (b : Nat),
                b ∈ GcdThresholds.w108 →
                  ∀ (c : Nat), c ∈ GcdThresholds.w108 → a < b → b < c → ¬(a.gcd b = a.gcd c ∧ a.gcd b = b.gcd c) := by
  sorry

theorem GcdThresholds.threshold125 :
    GcdThresholds.w125.length = 16 ∧
      GcdThresholds.w125.Nodup ∧
        (∀ (a : Nat), a ∈ GcdThresholds.w125 → 1 ≤ a ∧ a ≤ 125) ∧
          ∀ (a : Nat),
            a ∈ GcdThresholds.w125 →
              ∀ (b : Nat),
                b ∈ GcdThresholds.w125 →
                  ∀ (c : Nat), c ∈ GcdThresholds.w125 → a < b → b < c → ¬(a.gcd b = a.gcd c ∧ a.gcd b = b.gcd c) := by
  sorry

theorem GcdThresholds.threshold147 :
    GcdThresholds.w147.length = 17 ∧
      GcdThresholds.w147.Nodup ∧
        (∀ (a : Nat), a ∈ GcdThresholds.w147 → 1 ≤ a ∧ a ≤ 147) ∧
          ∀ (a : Nat),
            a ∈ GcdThresholds.w147 →
              ∀ (b : Nat),
                b ∈ GcdThresholds.w147 →
                  ∀ (c : Nat), c ∈ GcdThresholds.w147 → a < b → b < c → ¬(a.gcd b = a.gcd c ∧ a.gcd b = b.gcd c) := by
  sorry

theorem GcdThresholds.threshold160 :
    GcdThresholds.w160.length = 18 ∧
      GcdThresholds.w160.Nodup ∧
        (∀ (a : Nat), a ∈ GcdThresholds.w160 → 1 ≤ a ∧ a ≤ 160) ∧
          ∀ (a : Nat),
            a ∈ GcdThresholds.w160 →
              ∀ (b : Nat),
                b ∈ GcdThresholds.w160 →
                  ∀ (c : Nat), c ∈ GcdThresholds.w160 → a < b → b < c → ¬(a.gcd b = a.gcd c ∧ a.gcd b = b.gcd c) := by
  sorry

theorem GcdThresholds.threshold192 :
    GcdThresholds.w192.length = 19 ∧
      GcdThresholds.w192.Nodup ∧
        (∀ (a : Nat), a ∈ GcdThresholds.w192 → 1 ≤ a ∧ a ≤ 192) ∧
          ∀ (a : Nat),
            a ∈ GcdThresholds.w192 →
              ∀ (b : Nat),
                b ∈ GcdThresholds.w192 →
                  ∀ (c : Nat), c ∈ GcdThresholds.w192 → a < b → b < c → ¬(a.gcd b = a.gcd c ∧ a.gcd b = b.gcd c) := by
  sorry

end