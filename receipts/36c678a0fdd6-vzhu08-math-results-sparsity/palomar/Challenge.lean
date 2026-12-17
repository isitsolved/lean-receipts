module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 36c678a0fdd6; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Spine.values
--   Spine.restricted
--   Spine.treeValues

theorem Spine.sparsity :
    ∀ (k N : ℕ), 2 ^ (19001 * k) ≤ N → 2 ^ k * (Spine.values N).card ≤ 4002 * N := by
  sorry

theorem Spine.density_zero :
    Filter.Tendsto (fun N => ↑(Spine.values N).card / ↑N) Filter.atTop (nhds 0) := by
  sorry

theorem Spine.restricted_abundance :
    ∀ (N : ℕ), 129 ≤ N → N ^ 13 ≤ 129 ^ 13 * (Spine.restricted N).card ^ 20 := by
  sorry

theorem Spine.abundance :
    ∀ (N : ℕ), N ^ 13 ≤ 129 ^ 13 * (Spine.values N).card ^ 20 := by
  sorry

theorem Spine.tree_abundance :
    ∀ (N : ℕ), 129 ≤ N → N ^ 13 ≤ 129 ^ 13 * (Spine.treeValues N).card ^ 20 := by
  sorry

theorem Spine.tree_exponent :
    13 / 20 ≤ Filter.liminf (fun N => Real.log ↑(Spine.treeValues N).card / Real.log ↑N) Filter.atTop := by
  sorry

end