module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt dc7c9a768b8d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos404.Seven.lower7
--   Erdos404.Eleven.mass
--   Erdos404.Survival23.primes
--   Erdos404.Survival23.bound
--   Erdos404.Survival23.mass

theorem Erdos404.Seven.level7 :
    ∀ (m : ℕ),
      Erdos404.Seven.lower7 40999 ≤ ↑(Erdos404.OddPrimePositiveMeasure.KpMod 7 m).card / 7 ^ m := by
  sorry

theorem Erdos404.Seven.positive7 :
    0 < Erdos404.Eleven.mass 7 := by
  sorry

theorem Erdos404.Seven.integer7 :
    ∀ {Y : ℕ},
      1 ≤ Y →
        Erdos404.Seven.lower7 40999 / 2 ≤
          ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.HasFactSumDiv 7 a (padicValNat 7 a.factorial + Nat.log 7 Y)}.card / ↑Y := by
  sorry

theorem Erdos404.Eleven.level11 :
    ∀ (m : ℕ), 21 / 250 < ↑(Erdos404.OddPrimePositiveMeasure.KpMod 11 m).card / 11 ^ m := by
  sorry

theorem Erdos404.Eleven.positive11 :
    21 / 250 < Erdos404.Eleven.mass 11 := by
  sorry

theorem Erdos404.Eleven.integer11 :
    ∀ {Y : ℕ},
      1 ≤ Y →
        21 / 500 <
          ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.HasFactSumDiv 11 a (padicValNat 11 a.factorial + Nat.log 11 Y)}.card /
            ↑Y := by
  sorry

theorem Erdos404.Thirteen.level13 :
    ∀ (m : ℕ), 11 / 80 < ↑(Erdos404.OddPrimePositiveMeasure.KpMod 13 m).card / 13 ^ m := by
  sorry

theorem Erdos404.Thirteen.integer13 :
    ∀ {Y : ℕ},
      1 ≤ Y →
        11 / 80 / 13 ≤
          ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.HasFactSumDiv 13 a (padicValNat 13 a.factorial + Nat.log 13 Y)}.card /
            ↑Y := by
  sorry

theorem Erdos404.Survive.level17 :
    ∀ (m : ℕ), 9 / 100 < ↑(Erdos404.OddPrimePositiveMeasure.KpMod 17 m).card / 17 ^ m := by
  sorry

theorem Erdos404.Survive.integer17 :
    ∀ {Y : ℕ},
      1 ≤ Y →
        9 / 100 / 17 ≤
          ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.HasFactSumDiv 17 a (padicValNat 17 a.factorial + Nat.log 17 Y)}.card /
            ↑Y := by
  sorry

theorem Erdos404.Survive.level19 :
    ∀ (m : ℕ), 27 / 125 < ↑(Erdos404.OddPrimePositiveMeasure.KpMod 19 m).card / 19 ^ m := by
  sorry

theorem Erdos404.Survive.integer19 :
    ∀ {Y : ℕ},
      1 ≤ Y →
        27 / 125 / 19 ≤
          ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.HasFactSumDiv 19 a (padicValNat 19 a.factorial + Nat.log 19 Y)}.card /
            ↑Y := by
  sorry

theorem Erdos404.Survival23.levels :
    ∀ {p : ℕ},
      p ∈ Erdos404.Survival23.primes →
        ∀ (M : ℕ), Erdos404.Survival23.bound p ≤ ↑(Erdos404.OddPrimePositiveMeasure.KpMod p M).card / ↑p ^ M := by
  sorry

theorem Erdos404.Survival23.positive :
    ∀ {p : ℕ},
      p ∈ Erdos404.Survival23.primes →
        0 < Erdos404.Survival23.bound p ∧ Erdos404.Survival23.bound p ≤ Erdos404.Survival23.mass p := by
  sorry

theorem Erdos404.Survival23.integer_density :
    ∀ {p Y : ℕ},
      p ∈ Erdos404.Survival23.primes →
        1 ≤ Y →
          Erdos404.Survival23.bound p / ↑p ≤
            ↑{a ∈ Finset.Icc 1 Y | Erdos404.Foundations.HasFactSumDiv p a (padicValNat p a.factorial + Nat.log p Y)}.card /
              ↑Y := by
  sorry

end