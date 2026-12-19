module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 3ab8ed5d628a; check that it elaborates and says exactly what you mean. -/

@[expose] public section

theorem Theory.Kitaev457.positive :
    ∀ α ∈ Set.Icc 0 (457 / 1000),
      ∃ E e,
        (∀ (n : ℕ), UnsolvedTargets.Kitaev.ground (n + 3) α (E n)) ∧
          Filter.Tendsto (fun n => E n / ↑(n + 3)) Filter.atTop (nhds e) ∧ 0 < e := by
  sorry

theorem Theory.Kitaev457.first_zero_gt_457 :
    ∃ a,
      457 / 1000 < a ∧
        a ≤ 1 / 2 ∧ Theory.KitaevLimit.densityE a = 0 ∧ ∀ (α : ℝ), 0 ≤ α → α < a → 0 < Theory.KitaevLimit.densityE α := by
  sorry

theorem Theory.Kitaev457.first_zero_ring :
    ∃ a,
      457 / 1000 < a ∧
        a ≤ 1 / 2 ∧
          ∀ α ∈ Set.Icc 0 (1 / 2),
            ∃ E e,
              (∀ (n : ℕ), UnsolvedTargets.Kitaev.ground (n + 3) α (E n)) ∧
                Filter.Tendsto (fun n => E n / ↑(n + 3)) Filter.atTop (nhds e) ∧ (α < a → 0 < e) ∧ (α = a → e = 0) := by
  sorry

theorem Theory.Kitaev457.critical_window :
    ∀ (a : ℝ),
      (∀ α ∈ Set.Icc 0 (1 / 2),
          ∃ E e,
            (∀ (n : ℕ), UnsolvedTargets.Kitaev.ground (n + 3) α (E n)) ∧
              Filter.Tendsto (fun n => E n / ↑(n + 3)) Filter.atTop (nhds e) ∧ (α < a → 0 < e) ∧ (a ≤ α → e = 0)) →
        457 / 1000 < a ∧ a ≤ 1 / 2 := by
  sorry

end