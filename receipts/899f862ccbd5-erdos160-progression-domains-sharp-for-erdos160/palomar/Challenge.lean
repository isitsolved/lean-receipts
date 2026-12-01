module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 899f862ccbd5; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   ProgressionColours.Universal
--   ProgressionColours.count
--   ProgressionColours.Hits
--   ProgressionColours.Blocked
--   ProgressionColours.Valid
--   ProgressionColours.single_class
--   ProgressionColours.progression
--   ProgressionColours.Mono
--   ProgressionColours.RothBound
--   ProgressionColours.h
--   ProgressionColours.Insertion.Ensemble
--   ProgressionColours.Insertion.A
--   ProgressionColours.Insertion.B
--   ProgressionColours.Insertion.C
--   ProgressionColours.Insertion.Query
--   ProgressionColours.Insertion.insertAt
--   ProgressionColours.Insertion.low
--   ProgressionColours.Insertion.old

theorem ProgressionColours.sharp_for_erdos160 :
    ∀ (N : ℕ),
      2 ≤ N →
        ∃ S ⊆ Finset.range N,
          ProgressionColours.Universal N 2 S ∧
            S.card = 2 * ((N + 2) / 3) ∧ ∀ A ⊆ Finset.range N, ProgressionColours.Universal N 2 A → A.card ≤ S.card := by
  sorry

theorem ProgressionColours.sharp_universal_domain :
    ∀ (N L : ℕ),
      3 ≤ L →
        ∃ S ⊆ Finset.range N,
          ProgressionColours.Universal N (L - 1) S ∧
            S.card = N - ProgressionColours.count (L - 1) (N / L) (N % L) ∧
              ∀ A ⊆ Finset.range N, ProgressionColours.Universal N (L - 1) A → A.card ≤ S.card := by
  sorry

theorem ProgressionColours.sharp_transversal :
    ∀ (N L : ℕ),
      2 ≤ L →
        ∃ T,
          ProgressionColours.Hits N (L - 1) T ∧
            T.card = ProgressionColours.count (L - 1) (N / L) (N % L) ∧
              ∀ (S : Finset ℕ), ProgressionColours.Hits N (L - 1) S → T.card ≤ S.card := by
  sorry

theorem ProgressionColours.universal_iff :
    ∀ {N k : ℕ},
      2 ≤ k → ∀ S ⊆ Finset.range N, ProgressionColours.Universal N k S ↔ ProgressionColours.Hits N k (Finset.range N \ S) := by
  sorry

theorem ProgressionColours.blocked_realizable :
    ∀ {N k a d : ℕ},
      2 ≤ k →
        ProgressionColours.Blocked N k a d →
          ProgressionColours.Valid N k (ProgressionColours.single_class (ProgressionColours.progression a d k)) ∧
            ProgressionColours.Mono (ProgressionColours.single_class (ProgressionColours.progression a d k))
              (ProgressionColours.progression a d k) := by
  sorry

theorem ProgressionColours.mono_blocked :
    ∀ {α : Type u_1} {N k a d : ℕ} {c : ℕ → α},
      ProgressionColours.Valid N k c →
        0 < d →
          a + k * d < N →
            ProgressionColours.Mono c (ProgressionColours.progression a d k) → ProgressionColours.Blocked N k a d := by
  sorry

theorem ProgressionColours.pivot_covered :
    ∀ {k q r a d : ℕ},
      r ≤ k →
        ProgressionColours.Blocked ((k + 1) * q + r) k a d →
          r * (q + 1) ≤ a + r * d ∧ a + r * d < r * (q + 1) + ProgressionColours.count k q r := by
  sorry

theorem ProgressionColours.exact_cover_lower :
    ∀ {k q r : ℕ},
      r ≤ k → ∀ (T : Finset ℕ), ProgressionColours.Hits ((k + 1) * q + r) k T → ProgressionColours.count k q r ≤ T.card := by
  sorry

theorem ProgressionColours.transfer_three_free_bound :
    ∀ {N M K R : ℕ} (c : ℕ → Fin K),
      ProgressionColours.Valid N 2 c →
        3 * M ≤ 2 * N + 2 →
          (∀ A ⊆ Finset.range M, (∀ (a d : ℕ), 0 < d → ¬ProgressionColours.progression a d 2 ⊆ A) → A.card ≤ R) → M ≤ R * K := by
  sorry

theorem ProgressionColours.roth_to_colours :
    ∀ {b : ℝ},
      0 < b →
        ProgressionColours.RothBound b →
          ∃ c', 0 < c' ∧ ∀ᶠ (N : ℕ) in Filter.atTop, Real.exp (c' * Real.log ↑N ^ b) ≤ ↑(ProgressionColours.h N) := by
  sorry

theorem ProgressionColours.better_lower_from_roth :
    ProgressionColours.RothBound (1 / 9) →
      ∃ g,
        (g =O[Filter.atTop] fun n => ↑(ProgressionColours.h n)) ∧
          ∀ (C : ℝ), 0 < C → (fun n => Real.exp (C * Real.log ↑n ^ (1 / 12))) =o[Filter.atTop] g := by
  sorry

theorem ProgressionColours.better_upper_from_quarter :
    (∀ (ε : ℝ),
        0 < ε → ∀ᶠ (n : ℕ) in Filter.atTop, ↑(ProgressionColours.h n) ≤ ↑n ^ (1 / 4 + ε)) →
      ∃ g, (fun n => ↑(ProgressionColours.h n)) =O[Filter.atTop] g ∧ g =o[Filter.atTop] fun n => ↑n ^ (2 / 3) := by
  sorry

theorem ProgressionColours.Insertion.three_obstructions :
    ProgressionColours.Insertion.Ensemble
      {ProgressionColours.Insertion.A, ProgressionColours.Insertion.B, ProgressionColours.Insertion.C} := by
  sorry

theorem ProgressionColours.Insertion.obstruction_minimum :
    ∀ (S : Finset ProgressionColours.Insertion.Query),
      ProgressionColours.Insertion.Ensemble S → 3 ≤ S.card := by
  sorry

theorem ProgressionColours.Insertion.no_single_insertion :
    ∀ (p : Fin 78) (col : Fin 7),
      ¬ProgressionColours.Valid 78 2 (ProgressionColours.Insertion.insertAt ↑p ↑col) := by
  sorry

theorem ProgressionColours.Insertion.old_valid_checks :
    ∀ (a : Fin 77) (d : Fin 26),
      0 < ↑d →
        ↑a + 3 * ↑d < 77 →
          ProgressionColours.Insertion.low (ProgressionColours.Insertion.old ↑a)
              (ProgressionColours.Insertion.old (↑a + ↑d)) (ProgressionColours.Insertion.old (↑a + 2 * ↑d))
              (ProgressionColours.Insertion.old (↑a + 3 * ↑d)) =
            false := by
  sorry

end