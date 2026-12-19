module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt a5a5485794f3; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Longest.Family
--   Longest.Hit
--   Longest.Start
--   Longest.Long
--   Longest.Cut

theorem Longest.scan :
    ∀ (C : Longest.Family) (m n : Nat),
      (∃ i, i ≤ n ∧ ¬Longest.Hit C i (i + m)) ↔ ¬Longest.Hit C 0 m ∨ ∃ i, i < n ∧ Longest.Start C i m := by
  sorry

theorem Longest.sub :
    ∀ (C : Longest.Family) {i j u v : Nat}, i ≤ u → v ≤ j → Longest.Hit C u v → Longest.Hit C i j := by
  sorry

theorem Longest.atLeft :
    ∀ (C : Longest.Family) {i m : Nat}, Longest.Start C i m → ∃ b, i < b ∧ b ≤ i + 1 + m ∧ C i b := by
  sorry

theorem Longest.twoHits :
    ∀ (C : Longest.Family) {i j a b c d t : Nat},
      i ≤ a → a < b → b ≤ c → c < d → d ≤ j → C a b → C c d → (∀ (u : Nat), Longest.Hit C i u → t ≤ u) → Longest.Hit C t j := by
  sorry

theorem Longest.commonLetter :
    ∀ (C : Longest.Family) {b : Nat},
      (∀ (a d : Nat), C a d → b ≤ d) → (∀ (a d : Nat), C a d → a < b) → ∀ (a d : Nat), C a d → a ≤ b - 1 ∧ b - 1 < d := by
  sorry

theorem Longest.blockRounding :
    ∀ {i j B l r : Nat},
      0 < B → i ≤ j → i ≤ l → l < i + B → r ≤ j → j < r + B → r - l ≤ j - i ∧ j - i < r - l + 2 * B := by
  sorry

theorem Longest.splitUpper :
    ∀ (C : Longest.Family) {i r m : Nat},
      r ≤ m → Longest.Start C i m → Longest.Start C i r ∧ ¬Longest.Hit C (i + 1 + r) (i + 1 + m) ∨ Longest.Long C i r := by
  sorry

theorem Longest.splitLower :
    ∀ (C : Longest.Family) {i r m : Nat},
      r ≤ m → Longest.Start C i r → ¬Longest.Hit C (i + 1 + r) (i + 1 + m) → Longest.Start C i m ∨ Longest.Cut C (i + 1 + r) := by
  sorry

theorem Longest.decrement :
    ∀ (f : Nat → Rat) (a n : Nat),
      (List.map (fun i => f (a + i) - f (a + i + 1)) (List.range n)).sum = f a - f (a + n) := by
  sorry

theorem Longest.nearPair :
    ∀ (C : Longest.Family) {i k m : Nat},
      0 < k → k ≤ m → Longest.Start C i m → Longest.Start C (i + k) m → Longest.Long C (i + k) (m - k) := by
  sorry

theorem Longest.farPair :
    ∀ (C : Longest.Family) {i k r m : Nat},
      r < k →
        k ≤ m →
          Longest.Start C i m →
            Longest.Start C (i + k) m →
              Longest.Long C i r ∨ Longest.Start C i r ∧ ¬Longest.Hit C (i + 1 + r) (i + k) ∧ Longest.Start C (i + k) m := by
  sorry

theorem Longest.oneStep :
    ∀ (u v w p a b : Rat),
      0 ≤ p → u ≤ v → v - u ≤ a → w ≤ p * v → p * v - w ≤ b → -(p * a) ≤ u - w - (1 - p) * u ∧ u - w - (1 - p) * u ≤ b := by
  sorry

theorem Longest.iterate :
    ∀ (u : Nat → Rat) (q e : Rat),
      u 0 = 1 →
        0 ≤ q →
          q ≤ 1 →
            0 ≤ e →
              (∀ (i : Nat), -e ≤ u (i + 1) - q * u i ∧ u (i + 1) - q * u i ≤ e) →
                ∀ (j : Nat), -↑j * e ≤ u j - q ^ j ∧ u j - q ^ j ≤ ↑j * e := by
  sorry

end