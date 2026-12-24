module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 9d477a3f73bd; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.Barrier.encode
--   Letac.Packed.test
--   Letac.Packed.X
--   Letac.Packed.Y
--   Letac.Packed.total
--   Letac.Packed.Entry.weight
--   Letac.Packed.Entry.first
--   Letac.Packed.target
--   Letac.Packed.Entry.second

theorem Letac.Barrier.balance :
    ∀ {S D K : Type} [inst : Fintype S] [inst_1 : Fintype D] [inst_2 : Fintype K] (p : S → ℝ)
      (q : D → ℝ) (X : S → K → ℝ) (Y : D → K → ℝ),
      (∀ (i : K), ∑ s, p s * X s i = ∑ d, q d * Y d i) →
        ∀ (h : K → ℝ), ∑ s, p s * ∑ i, h i * X s i = ∑ d, q d * ∑ i, h i * Y d i := by
  sorry

theorem Letac.Barrier.barrier :
    ∀ {S D : Type} [inst : Fintype S] [inst_1 : Fintype D] (p : S → ℝ) (q : D → ℝ)
      (sco bonus : S → ℝ) (cost : D → ℝ),
      (∀ (s : S), 0 < p s) →
        (∀ (d : D), 0 < q d) →
          0 ≤ ∑ s, p s * bonus s →
            ∑ s, p s * sco s = ∑ d, q d * cost d →
              (∀ (s : S), sco s + bonus s ≤ 0) →
                (∀ (d : D), 0 ≤ cost d) →
                  (∀ (s : S), sco s + bonus s = 0) ∧ (∀ (d : D), cost d = 0) ∧ ∑ s, p s * bonus s = 0 := by
  sorry

theorem Letac.Barrier.onLargeRow :
    ∀ {K : Type} (t : Finset K) (g : K → ℝ) (a : K → K → ℝ),
      (∀ i ∈ t, g i + a i i = 0) →
        (∀ i ∈ t, ∀ j ∈ t, i ≠ j → g i + g j + a i i + a j j + 2 * a i j = 0) → ∑ i ∈ t, g i + ∑ i ∈ t, ∑ j ∈ t, a i j = 0 := by
  sorry

theorem Letac.Barrier.digits :
    ∀ {b : ℕ},
      0 < b →
        ∀ (xs ys : List ℕ),
          xs.length = ys.length →
            (∀ t ∈ xs, t < b) → (∀ t ∈ ys, t < b) → Letac.Barrier.encode b xs = Letac.Barrier.encode b ys → xs = ys := by
  sorry

theorem Letac.Packed.legalX :
    Letac.Packed.test Letac.Packed.X = true := by
  sorry

theorem Letac.Packed.legalY :
    Letac.Packed.test Letac.Packed.Y = true := by
  sorry

theorem Letac.Packed.widthX :
    Letac.Packed.total Letac.Packed.Entry.weight Letac.Packed.X < 2 ^ 200 := by
  sorry

theorem Letac.Packed.widthY :
    Letac.Packed.total Letac.Packed.Entry.weight Letac.Packed.Y < 2 ^ 200 := by
  sorry

theorem Letac.Packed.totalX :
    Letac.Packed.total Letac.Packed.Entry.first Letac.Packed.X = Letac.Packed.target := by
  sorry

theorem Letac.Packed.totalY :
    Letac.Packed.total Letac.Packed.Entry.first Letac.Packed.Y = Letac.Packed.target := by
  sorry

theorem Letac.Packed.exchange :
    Letac.Packed.total Letac.Packed.Entry.second Letac.Packed.X =
      Letac.Packed.total Letac.Packed.Entry.second Letac.Packed.Y := by
  sorry

end