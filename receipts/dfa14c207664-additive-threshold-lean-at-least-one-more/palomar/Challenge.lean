module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt dfa14c207664; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   AdditiveThreshold.allSums
--   AdditiveThreshold.gridSize

theorem AdditiveThreshold.at_least_one_more :
    ∀ (xs : List ℕ),
      (∀ i ∈ xs, 0 < i) → xs.length + 1 ≤ (AdditiveThreshold.allSums xs).card := by
  sorry

theorem AdditiveThreshold.unequal_pair_growth :
    ∀ (xs : List ℕ) (a b : ℕ),
      0 < a → 0 < b → a ≠ b → (∀ i ∈ xs, 0 < i) → xs.length + 4 ≤ (AdditiveThreshold.allSums (xs ++ [a, b])).card := by
  sorry

theorem AdditiveThreshold.flag_product_bound :
    ∀ (es : List ℕ), 2 ^ es.length * (es.sum + 2) ≤ 2 * AdditiveThreshold.gridSize es := by
  sorry

theorem AdditiveThreshold.two_block_equality :
    ∀ (s t : ℕ), 0 < s → 0 < t → ((s + 1) * (t + 1) = 2 * (s + t) ↔ s = 1 ∨ t = 1) := by
  sorry

theorem AdditiveThreshold.high_rank_gap :
    ∀ (d k : ℕ), 3 ≤ d → 4 ≤ k → d ≤ k → ↑d * (2 * ↑k - 1) + 2 < 2 ^ d * (↑k - ↑d + 2) := by
  sorry

theorem AdditiveThreshold.count_pairs :
    ∀ (r q s : ℕ),
      2 * ∑ i ∈ Finset.range q, (r * (q - 1 - i) + s) = r * q * (q - 1) + 2 * q * s := by
  sorry

theorem AdditiveThreshold.repeated_sums :
    ∀ (a r : ℕ),
      AdditiveThreshold.allSums (List.replicate r a) = Finset.image (fun j => j * a) (Finset.range (r + 1)) := by
  sorry

theorem AdditiveThreshold.repeated_and_one :
    ∀ (a b r v : ℕ),
      v ∈ AdditiveThreshold.allSums (b :: List.replicate r a) ↔ (∃ j ≤ r, j * a = v) ∨ ∃ j ≤ r, b + j * a = v := by
  sorry

end