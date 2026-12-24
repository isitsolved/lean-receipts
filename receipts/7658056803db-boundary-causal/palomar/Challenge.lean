module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 7658056803db; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Letac.Edge.Seq
--   Letac.Edge.tailSum
--   Letac.Edge.conv
--   Letac.Edge.Bit

theorem Letac.Edge.causal :
    ∀ (A B D : Letac.Edge.Seq) (n k : Nat),
      k ≤ n → (∀ (i : Nat), i < n → B i = D i) → Letac.Edge.tailSum A B n k = Letac.Edge.tailSum A D n k := by
  sorry

theorem Letac.Edge.addTail :
    ∀ (A B D : Letac.Edge.Seq) (n k : Nat),
      Letac.Edge.tailSum A (fun i => B i + D i) n k = Letac.Edge.tailSum A B n k + Letac.Edge.tailSum A D n k := by
  sorry

theorem Letac.Edge.jump :
    ∀ (A B D H : Letac.Edge.Seq) (n : Nat),
      A 0 = 1 →
        (∀ (i : Nat), i < n → H i = B i + D i) →
          Letac.Edge.conv A H n = Letac.Edge.conv A B n + Letac.Edge.conv A D n + H n - B n - D n := by
  sorry

theorem Letac.Edge.early :
    ∀ (c cp t j k : Int),
      Letac.Edge.Bit c →
        Letac.Edge.Bit cp →
          Letac.Edge.Bit j → Letac.Edge.Bit k → 3 * t = j + 2 * k → cp = j + k - c → t = cp ∧ t = c ∧ j = c ∧ k = c := by
  sorry

theorem Letac.Edge.transfer :
    ∀ (A B D H P C Cp J K : Letac.Edge.Seq) (N : Nat),
      A 0 = 1 →
        (∀ (n : Nat), n < N → Letac.Edge.Bit (C n) ∧ Letac.Edge.Bit (Cp n) ∧ Letac.Edge.Bit (J n) ∧ Letac.Edge.Bit (K n)) →
          (∀ (n : Nat), n < N → 3 * (Letac.Edge.conv A B n + Letac.Edge.conv A D n) = J n + 2 * K n) →
            (∀ (n : Nat), n < N → Cp n = J n + K n - C n) →
              (∀ (n : Nat), n < N → P n ≠ 0 → Letac.Edge.conv A B n + Letac.Edge.conv A D n = 0) →
                (∀ (n : Nat), n < N → (∀ (i : Nat), i < n → P i = 0) → Cp n = Letac.Edge.conv A H n + P n) →
                  (∀ (n : Nat), n < N → 0 ≤ P n ∧ 0 ≤ Letac.Edge.conv A H n) →
                    ∀ (n : Nat), n < N → P n = 0 ∧ H n = B n + D n ∧ J n = C n ∧ K n = C n := by
  sorry

theorem Letac.Edge.second :
    ∀ (A B D H : Letac.Edge.Seq) (N : Nat),
      A 0 = 1 →
        (∀ (i : Nat), i < N → H i = B i + D i) →
          Letac.Edge.Bit (D N) →
            0 ≤ H N →
              Letac.Edge.conv A B N = 0 →
                ∀ (j s w p r l k : Int),
                  j = Letac.Edge.conv A D N →
                    0 ≤ j ∧ 0 ≤ s ∧ 0 ≤ w ∧ 0 ≤ p ∧ 0 ≤ r →
                      j - 2 * s + w = 1 →
                        -j + 2 * s - 2 * w + p + 1 = 0 →
                          s + w + r = 1 →
                            Letac.Edge.Bit l ∧ Letac.Edge.Bit k ∧ Letac.Edge.Bit (Letac.Edge.conv A H N) →
                              3 * j - 10 * s - w + 2 = l + 2 * k →
                                Letac.Edge.conv A H N = l + k - 1 →
                                  B N = 0 → j = 0 ∧ s = 0 ∧ w = 1 ∧ p = 1 ∧ r = 0 ∧ l = 1 ∧ k = 0 := by
  sorry

theorem Letac.Edge.third :
    ∀ (j s w p r t l k : Int),
      0 ≤ j ∧ 0 ≤ s ∧ 0 ≤ w ∧ 0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ t →
        j - 2 * s + w + 2 = 1 →
          -j + 2 * s - 2 * w + p + t - 1 = 0 →
            s + w + r - t - 2 = 0 →
              Letac.Edge.Bit l ∧ Letac.Edge.Bit k →
                3 * j - 10 * s - w + 2 * t + 10 - 2 = l + 2 * k →
                  j = 1 ∧ s = 1 ∧ w = 0 ∧ p = 0 ∧ r = 1 ∧ t = 0 ∧ l = 1 ∧ k = 0 := by
  sorry

theorem Letac.Edge.gap :
    ∀ (o j s w p r x q : Int),
      0 ≤ o ∧ 0 ≤ j ∧ 0 ≤ s ∧ 0 ≤ w ∧ 0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ x →
        o + j - 2 * s + w = 1 →
          -j + 2 * s - 2 * w + p + x = 0 →
            s + w + r - x = 0 →
              o = 0 →
                3 * j - 10 * s - w + 2 * x = q →
                  0 ≤ q ∧ q ≤ 3 →
                    x = 0 ∧ j = 1 ∧ p = 1 ∧ q = 3 ∨
                      x = 1 ∧ j = 3 ∧ s = 1 ∧ q = 1 ∨ x = 1 ∧ w = 1 ∧ p = 1 ∧ q = 1 ∨ x = 2 ∧ w = 1 ∧ r = 1 ∧ q = 3 := by
  sorry

theorem Letac.Edge.emptySide :
    ∀ (c o p r x : Int),
      0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ x → o = c → p + x = 0 → r - x = 0 → o = c ∧ p = 0 ∧ r = 0 ∧ x = 0 := by
  sorry

theorem Letac.Edge.thirdCorrection :
    ∀ (pq square trace q : Int),
      square = pq - -1 - 1 → q = trace + 2 * square - -10 - 2 → q = trace + 2 * pq + 8 := by
  sorry

theorem Letac.Edge.thirdIfS :
    ∀ (j s w p r t q : Int),
      0 ≤ j ∧ 0 ≤ s ∧ 0 ≤ w ∧ 0 ≤ p ∧ 0 ≤ r ∧ 0 ≤ t →
        j - 2 * s + w + 2 = 1 →
          -j + 2 * s - 2 * w + p + t - 4 = 0 →
            s + w + r - t + 2 = 0 → q = 3 * j - 10 * s - w + 2 * (t - 3 - 1) + 10 - 2 → q < 0 := by
  sorry

end