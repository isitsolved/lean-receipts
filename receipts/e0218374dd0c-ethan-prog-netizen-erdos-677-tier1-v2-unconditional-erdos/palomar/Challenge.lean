module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt e0218374dd0c; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos677Tier1.L

theorem Erdos677Tier1.erdos_677_k1 :
    ∀ {m n : Nat}, n + 1 ≤ m → Erdos677Tier1.L 1 m ≠ Erdos677Tier1.L 1 n := by
  sorry

theorem Erdos677Tier1.erdos_677_k2 :
    ∀ {m n : Nat}, n + 1 ≤ m → Erdos677Tier1.L 2 m ≠ Erdos677Tier1.L 2 n := by
  sorry

theorem Erdos677Tier1.erdos_677_k4 :
    ∀ (m n : Nat), m ≥ n + 4 → Erdos677Tier1.L 4 m ≠ Erdos677Tier1.L 4 n := by
  sorry

theorem Erdos677Tier1.erdos_677_k4_strong :
    ∀ (m n : Nat), m ≥ n + 2 → Erdos677Tier1.L 4 m ≠ Erdos677Tier1.L 4 n := by
  sorry

theorem Erdos677Tier1.erdos_677_adjacent_all_k :
    ∀ {k n : Nat}, 1 ≤ k → Erdos677Tier1.L k (n + k) ≠ Erdos677Tier1.L k n := by
  sorry

theorem Erdos677Tier1.erdos_677_of_large_shift :
    ∀ {k m n : Nat},
      1 ≤ k → k * (n + k) < m + k → Erdos677Tier1.L k m ≠ Erdos677Tier1.L k n := by
  sorry

theorem Erdos677Tier1.erdos_677_linear_shift_C2 :
    ∀ {k m n : Nat},
      432 ≤ k → n + k ≤ m → m - n ≤ 2 * k → k ^ 8 < m + k → Erdos677Tier1.L k m ≠ Erdos677Tier1.L k n := by
  sorry

theorem Erdos677Tier1.erdos_677_linear_shift_C3 :
    ∀ {k m n : Nat},
      1720 ≤ k → n + k ≤ m → m - n ≤ 3 * k → k ^ 10 < m + k → Erdos677Tier1.L k m ≠ Erdos677Tier1.L k n := by
  sorry

theorem Erdos677Tier1.erdos_677_linear_shift_C4 :
    ∀ {k m n : Nat},
      16416 ≤ k → n + k ≤ m → m - n ≤ 4 * k → k ^ 12 < m + k → Erdos677Tier1.L k m ≠ Erdos677Tier1.L k n := by
  sorry

theorem Erdos677Tier1.erdos_677_linear_shift_explicit :
    ∀ {C k m n : Nat},
      1 ≤ C →
        1 ≤ k →
          n + k ≤ m → m - n ≤ C * k → 4 * 4 ^ (2 * (C + 1)) ≤ k → k ^ 4 < m + k → Erdos677Tier1.L k m ≠ Erdos677Tier1.L k n := by
  sorry

theorem Erdos677Tier1.erdos_677_of_m_ge_three_n_plus_two_k :
    ∀ {k m n : Nat},
      1 ≤ k → 3 * n + 2 * k ≤ m → Erdos677Tier1.L k m ≠ Erdos677Tier1.L k n := by
  sorry

theorem Erdos677Tier1.erdos_677_of_m_le_two_k :
    ∀ {k m n : Nat},
      1 ≤ k → n + k ≤ m → m ≤ 2 * k → Erdos677Tier1.L k m ≠ Erdos677Tier1.L k n := by
  sorry

theorem Erdos677Tier1.erdos_677_of_n_eq_zero :
    ∀ {k m : Nat}, 1 ≤ k → k ≤ m → Erdos677Tier1.L k m ≠ Erdos677Tier1.L k 0 := by
  sorry

theorem Erdos677Tier1V2.erdos_677_of_sharpModulus_dvd_diff :
    ∀ {m n k : Nat},
      k ≥ 1 → n < m → Erdos677CRTAdversary.sharpModulus k ∣ m - n → Erdos677Tier1.L k m ≠ Erdos677Tier1.L k n := by
  sorry

theorem Erdos677Tier1V2.erdos_677_k3_minimal_smooth :
    ∀ {m n : Nat},
      m ≥ n + 3 →
        Erdos677MinimalSmoothLCM.MinimalSmoothLCM m 3 →
          Erdos677MinimalSmoothLCM.MinimalSmoothLCM n 3 → Erdos677Tier1.L 3 m ≠ Erdos677Tier1.L 3 n := by
  sorry

theorem Erdos677Tier1V2.not_bilu_tichy_standard_pair_all_k_ge_3 :
    ∀ {k A B : Nat},
      3 ≤ k → B < A → ¬Erdos677BiluTichy.IsBiluTichyComposition k A B := by
  sorry

end