module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 62c17aae437f; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   BlockWeight.Weight
--   BlockWeight.Unbounded
--   BlockWeight.Thin
--   BlockWeight.coeff
--   BlockWeight.Saturates
--   BlockWeight.Bounds
--   BlockWeight.blockNorm
--   BlockWeight.distance
--   BlockWeight.domain

theorem BlockWeight.largest_prefix :
    ∀ {d : ℕ → ℝ},
      Antitone d → ∀ (s : Finset ℕ), ∑ i ∈ s, d i ≤ ∑ i ∈ Finset.range s.card, d i := by
  sorry

theorem BlockWeight.greedy :
    ∀ {φ : ℕ → ℝ},
      BlockWeight.Weight φ →
        BlockWeight.Unbounded φ →
          BlockWeight.Thin φ → Antitone (BlockWeight.coeff φ) ∧ BlockWeight.Saturates φ (BlockWeight.coeff φ) := by
  sorry

theorem BlockWeight.all_weights :
    ∀ {φ : ℕ → ℝ},
      BlockWeight.Weight φ → BlockWeight.Unbounded φ → ∃ d, Antitone d ∧ BlockWeight.Saturates φ d := by
  sorry

theorem BlockWeight.witness :
    ∀ {𝕜 : Type} [inst : RCLike 𝕜] {E : ℕ → Type} [inst_1 : (i : ℕ) → NormedAddCommGroup (E i)]
      [inst_2 : (i : ℕ) → NormedSpace 𝕜 (E i)] {φ : ℕ → ℝ},
      BlockWeight.Weight φ →
        ∀ {d : ℕ → ℝ},
          BlockWeight.Saturates φ d →
            ∀ (ν : ℕ ↪ ℕ) (f : (j : ℕ) → E (ν j) →L[𝕜] 𝕜),
              (∀ (j : ℕ), ‖f j‖ = 1) →
                ∃ z,
                  BlockWeight.Bounds φ z 1 ∧
                    BlockWeight.blockNorm φ z = 1 ∧ BlockWeight.distance φ z (BlockWeight.domain φ ν f) = 1 := by
  sorry

theorem BlockWeight.distance_iff :
    ∀ {𝕜 : Type} [inst : RCLike 𝕜] {E : ℕ → Type} [inst_1 : (i : ℕ) → NormedAddCommGroup (E i)]
      [inst_2 : (i : ℕ) → NormedSpace 𝕜 (E i)] {φ : ℕ → ℝ},
      BlockWeight.Weight φ →
        ∀ (ν : ℕ ↪ ℕ) (f : (j : ℕ) → E (ν j) →L[𝕜] 𝕜),
          (∀ (j : ℕ), ‖f j‖ = 1) →
            ((∃ z,
                BlockWeight.Bounds φ z 1 ∧
                  BlockWeight.blockNorm φ z = 1 ∧ BlockWeight.distance φ z (BlockWeight.domain φ ν f) = 1) ↔
              BlockWeight.Unbounded φ) := by
  sorry

end