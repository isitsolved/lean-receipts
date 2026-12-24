module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e4b578407566; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.Chain.Data
--   Letac.Chain.Lost
--   Letac.Chain.Extra
--   Letac.Chain.Mask
--   Letac.Chain.Hit

theorem Letac.Chain.leastLost :
    ∀ (d : Letac.Chain.Data) (m : Nat),
      Letac.Chain.Lost d.L d.H m →
        ∃ n, n ≤ m ∧ Letac.Chain.Lost d.L d.H n ∧ ∀ (t : Nat), t < n → ¬Letac.Chain.Lost d.L d.H t := by
  sorry

theorem Letac.Chain.displaced :
    ∀ (d : Letac.Chain.Data) (n : Nat),
      n < d.s → Letac.Chain.Lost d.L d.H n → ∃ x r, 0 < x ∧ d.A x ∧ x + r = n ∧ Letac.Chain.Extra d.L d.H r ∧ ¬d.W r := by
  sorry

theorem Letac.Chain.origin :
    ∀ (d : Letac.Chain.Data) (n r : Nat),
      n < d.s →
        r < n →
          (∀ (t : Nat), t < n → ¬Letac.Chain.Lost d.L d.H t) →
            Letac.Chain.Extra d.L d.H r → ¬d.W r → ∃ y t, 0 < y ∧ d.A y ∧ d.W t ∧ y + t = r := by
  sorry

theorem Letac.Chain.chain :
    ∀ (d : Letac.Chain.Data),
      ∃ u x y t n,
        0 < u ∧
          0 < x ∧
            0 < y ∧
              d.A u ∧
                d.A x ∧
                  d.A y ∧
                    d.W t ∧
                      x + y + t = n ∧
                        Letac.Chain.Lost d.L d.H n ∧ u + n ≤ d.s ∧ ∀ (j : Nat), j < n → ¬Letac.Chain.Lost d.L d.H j := by
  sorry

theorem Letac.Chain.spacing :
    ∀ (d : Letac.Chain.Data) (g : Nat),
      (∀ (j : Nat), 0 < j → d.A j → g ≤ j) → 3 * g ≤ d.s ∧ 3 * g ≤ d.f := by
  sorry

theorem Letac.Chain.twoShifts :
    ∀ (d : Letac.Chain.Data), ∃ u v, 0 < u ∧ 0 < v ∧ u ≠ v ∧ d.A u ∧ d.A v ∧ u < d.f ∧ v < d.f := by
  sorry

theorem Letac.Chain.shiftFromPair :
    ∀ (A B C D : Letac.Chain.Mask) (f i j : Nat),
      B j →
        C i →
          i + j = f →
            0 < i →
              ¬Letac.Chain.Hit C D f →
                (∀ (v : Nat), v < f → Letac.Chain.Hit C B v → Letac.Chain.Hit A D v) →
                  C 0 → ∃ k, 0 < k ∧ k < f ∧ A k ∧ Letac.Chain.Hit C D (f - k) := by
  sorry

theorem Letac.Chain.additiveGap :
    ∀ (d : Letac.Chain.Data),
      ∃ u x y t n,
        0 < u ∧
          0 < x ∧
            0 < y ∧
              d.A u ∧
                d.A x ∧
                  d.A y ∧
                    d.W t ∧
                      x + y + t = n ∧
                        ¬d.A (x + y) ∧
                          Letac.Chain.Lost d.L d.H n ∧ u + n ≤ d.s ∧ ∀ (j : Nat), j < n → ¬Letac.Chain.Lost d.L d.H j := by
  sorry

theorem Letac.Chain.notClosed :
    ∀ (d : Letac.Chain.Data), (∀ (x y : Nat), d.A x → d.A y → x + y < d.f → d.A (x + y)) → False := by
  sorry

theorem Letac.Chain.twoLowerBounds :
    ∀ (d : Letac.Chain.Data) (g m : Nat),
      (∀ (j : Nat), 0 < j → d.A j → g ≤ j) →
        (∀ (n : Nat), n < d.s → Letac.Chain.Lost d.L d.H n → (∀ (j : Nat), j < n → ¬Letac.Chain.Lost d.L d.H j) → m ≤ n) →
          m + g ≤ d.s ∧ 3 * g ≤ d.s ∧ d.s ≤ d.f := by
  sorry

theorem Letac.Chain.squareSign :
    ∀ (b v ab bq abq : Int), ab ≤ 1 → b ≤ v → bq = -1 + b → abq = ab - 2 * v → bq < 0 ∨ abq < 0 := by
  sorry

theorem Letac.Chain.firstNegative :
    ∀ (m atA atB left right common : Int),
      0 < m →
        atA = left - m →
          atB = right - m →
            0 ≤ atA →
              0 ≤ atB →
                common ≤ 1 → left + right - m ≤ common → m = 1 ∧ left = 1 ∧ right = 1 ∧ common = 1 ∧ atA = 0 ∧ atB = 0 := by
  sorry

theorem Letac.Chain.ratioSpacing :
    ∀ (dlt m g g' u n s f i k : Nat),
      min g g' + dlt ≤ m → m ≤ i → dlt ≤ k → i + k ≤ n → g ≤ u → u + n ≤ s → s ≤ f → g + min g g' + 2 * dlt ≤ f := by
  sorry

theorem Letac.Chain.occupied :
    ∀ (v w d : Nat) (p : Prop),
      v ≠ w → v = 0 ∨ d ≤ v → w = 0 ∨ d ≤ w → (v = 0 → p) → (w = 0 → p) → (d < v → p) → (d < w → p) → p := by
  sorry

theorem Letac.Chain.shiftWitness :
    ∀ (x m v d : Nat) (a c b : Letac.Chain.Mask),
      x + v = m → d < v → a x → (∀ (i : Nat), a i → i + d < m → c (i + d)) → b v → Letac.Chain.Hit c b (m + d) := by
  sorry

theorem Letac.Chain.strictSpacing :
    ∀ (dlt m g g' u n s f i k : Nat) (p : Letac.Chain.Mask),
      min g g' + dlt ≤ m →
        m ≤ i →
          dlt ≤ k →
            i + k ≤ n →
              g ≤ u →
                u + n ≤ s →
                  s ≤ f → p (m + dlt) → ¬p n → m + dlt < n ∧ g + min g g' + 2 * dlt < s ∧ g + min g g' + 2 * dlt < f := by
  sorry

end