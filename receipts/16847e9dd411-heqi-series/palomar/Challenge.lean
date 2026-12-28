module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 16847e9dd411; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   HeQi.S
--   HeQi.AM
--   HeQi.P

theorem HeQi.series :
    ∀ (m i : ℕ) (x : ℝ), HasSum (fun j => x ^ j / (↑j.factorial * ↑((j + m + i).choose i))) (HeQi.S m i x) := by
  sorry

theorem HeQi.heqi_G :
    ∀ (m n k l : ℕ),
      HeQi.AM fun x => HeQi.S m (n + l) x * HeQi.S (m + k) n x - HeQi.S m n x * HeQi.S (m + k) (n + l) x := by
  sorry

theorem HeQi.heqi_H :
    ∀ (n a b c d : ℕ),
      a ≤ b →
        a ≤ c →
          a + d = b + c → HeQi.AM fun x => HeQi.S d (n + 1) x * HeQi.S a (n + 1) x - HeQi.S c (n + 1) x * HeQi.S b (n + 1) x := by
  sorry

theorem HeQi.heqi_J :
    ∀ (m a b c d : ℕ),
      a ≤ b →
        b ≤ c →
          a + d = b + c →
            ∀ (A : ℝ),
              (HeQi.AM fun x => HeQi.S m c x * HeQi.S m b x - A * (HeQi.S m d x * HeQi.S m a x)) ↔
                A ≤ ↑b.factorial * ↑c.factorial / (↑a.factorial * ↑d.factorial) := by
  sorry

theorem HeQi.heqi_K :
    ∀ (m a b c d : ℕ),
      a < b →
        b ≤ c →
          a + d = b + c →
            ∀ (B : ℝ),
              (HeQi.AM fun x => HeQi.S m d x * HeQi.S m a x - B * (HeQi.S m c x * HeQi.S m b x)) ↔ B ≤ ↑a * ↑d / (↑b * ↑c) := by
  sorry

theorem HeQi.heqi_K_zero :
    ∀ (m b c d : ℕ),
      0 < b → 0 < c → ∀ (B : ℝ), 0 < B → ¬HeQi.AM fun x => HeQi.S m d x * HeQi.S m 0 x - B * (HeQi.S m c x * HeQi.S m b x) := by
  sorry

theorem HeQi.fifth :
    (∀ (n : ℕ),
        0 < n → HeQi.AM fun x => HeQi.P 0 (n + 1) x * HeQi.P 1 n x - HeQi.P 1 (n + 1) x * HeQi.P 0 n x) ∧
      (∀ (n : ℕ), 0 < n → HeQi.AM fun x => HeQi.P 2 n x * HeQi.P 0 n x - HeQi.P 1 n x ^ 2) ∧
        ∀ (n : ℕ), HeQi.AM fun x => HeQi.P 1 (n + 1) x ^ 2 - (↑n + 1) / (↑n + 2) * (HeQi.P 1 (n + 2) x * HeQi.P 1 n x) := by
  sorry

end