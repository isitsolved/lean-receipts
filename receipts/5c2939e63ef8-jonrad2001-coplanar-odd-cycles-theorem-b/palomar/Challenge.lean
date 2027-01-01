module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 5c2939e63ef8; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   PlanarCycles.InT
--   PlanarCycles.Minimum
--   PlanarCycles.QMinimum
--   PlanarCycles.SmallPrimeCondition
--   PlanarCycles.Vec
--   PlanarCycles.sq
--   PlanarCycles.dot
--   PlanarCycles.Frame
--   PlanarCycles.ExistsWalk
--   PlanarCycles.Triple
--   PlanarCycles.Walk
--   PlanarCycles.QVec
--   PlanarCycles.QWalk

theorem PlanarCycles.theorem_B :
    ∀ {r : ℕ},
      Nat.Prime r →
        7 ≤ r →
          ∃ t,
            StrictMono t ∧
              (∀ (i : ℕ),
                  PlanarCycles.InT (t i) ∧
                    PlanarCycles.Minimum (t i) r ∧
                      PlanarCycles.QMinimum (t i) r ∧
                        (∀ (u : ℕ),
                            0 < u →
                              PlanarCycles.Minimum (u ^ 2 * t i) r ∧
                                PlanarCycles.QMinimum (u ^ 2 * t i) r ∧ (Odd u → PlanarCycles.InT (u ^ 2 * t i))) ∧
                          ∃ P k,
                            Nat.Prime P ∧
                              Odd P ∧
                                r < P ∧
                                  0 < k ∧
                                    Odd k ∧
                                      (r % 8 ≠ 1 ∧
                                          Squarefree (2 * P) ∧ t i = 2 * P * k ^ 2 ∧ PlanarCycles.QMinimum (2 * P) r ∨
                                        r % 8 = 1 ∧
                                          ∃ p,
                                            Nat.Prime p ∧
                                              Odd p ∧
                                                p ≠ P ∧
                                                  Squarefree (2 * p * P) ∧
                                                    t i = 2 * p * P * k ^ 2 ∧ PlanarCycles.QMinimum (2 * p * P) r)) ∧
                ∀ (i j : ℕ), i ≠ j → ¬IsSquare (↑(t i) / ↑(t j)) := by
  sorry

theorem PlanarCycles.refined_frame_minima :
    ∀ {r d m L : ℕ},
      Nat.Prime r →
        7 ≤ r →
          0 < d →
            d < r →
              d * r % 8 = 3 →
                PlanarCycles.InT (2 * m) →
                  PlanarCycles.SmallPrimeCondition r (2 * m) →
                    Odd L →
                      ∀ {n e : PlanarCycles.Vec},
                        PlanarCycles.sq n = ↑(d * r) →
                          PlanarCycles.sq e = ↑(L ^ 2 * (2 * m)) →
                            PlanarCycles.dot n e = 0 →
                              ∃ k,
                                0 < k ∧
                                  Odd k ∧
                                    PlanarCycles.QMinimum (2 * m) r ∧
                                      PlanarCycles.InT (2 * m * k ^ 2) ∧
                                        ∀ (u : ℕ),
                                          0 < u →
                                            PlanarCycles.Minimum (u ^ 2 * (2 * m * k ^ 2)) r ∧
                                              PlanarCycles.QMinimum (u ^ 2 * (2 * m * k ^ 2)) r ∧
                                                (Odd u → PlanarCycles.InT (u ^ 2 * (2 * m * k ^ 2))) := by
  sorry

theorem PlanarCycles.choose_refined :
    ∀ {r : ℕ},
      Nat.Prime r →
        7 ≤ r →
          ∀ (N : ℕ),
            ∃ d m P,
              0 < d ∧
                d ≤ 7 ∧
                  d < r ∧
                    d * r % 8 = 3 ∧
                      Odd m ∧
                        IsCoprime ↑m ↑(d * r) ∧
                          ↑(d * r) ∣ ↑m + 2 ∧
                            (∃ t, ↑m ∣ t ^ 2 + 2) ∧
                              (∃ x, ↑m ∣ 2 * x ^ 2 - ↑(d * r)) ∧
                                PlanarCycles.InT (2 * m) ∧
                                  PlanarCycles.SmallPrimeCondition r (2 * m) ∧
                                    Nat.Prime P ∧
                                      N < P ∧ (r % 8 ≠ 1 ∧ m = P ∨ r % 8 = 1 ∧ ∃ p, Nat.Prime p ∧ p ≠ P ∧ m = p * P) := by
  sorry

theorem PlanarCycles.perpendicular_scaled :
    ∀ {D m : ℕ},
      D % 8 = 3 →
        Odd m →
          IsCoprime ↑m ↑D →
            ↑D ∣ ↑m + 2 →
              (∃ t, ↑m ∣ t ^ 2 + 2) →
                (∃ r, ↑m ∣ 2 * r ^ 2 - ↑D) →
                  ∃ L n e,
                    Odd L ∧ PlanarCycles.sq n = ↑D ∧ PlanarCycles.sq e = ↑(L ^ 2 * (2 * m)) ∧ PlanarCycles.dot n e = 0 := by
  sorry

theorem PlanarCycles.prime_square_classes :
    ∀ {r : ℕ},
      Nat.Prime r →
        7 ≤ r →
          ∃ t,
            StrictMono t ∧
              (∀ (i : ℕ),
                  PlanarCycles.InT (t i) ∧
                    PlanarCycles.Minimum (t i) r ∧
                      PlanarCycles.QMinimum (t i) r ∧
                        ∀ (u : ℕ),
                          0 < u →
                            PlanarCycles.Minimum (u ^ 2 * t i) r ∧
                              PlanarCycles.QMinimum (u ^ 2 * t i) r ∧ (Odd u → PlanarCycles.InT (u ^ 2 * t i))) ∧
                ∀ (i j : ℕ), i ≠ j → ¬IsSquare (↑(t i) / ↑(t j)) := by
  sorry

theorem PlanarCycles.prime_realization :
    ∀ {r : ℕ},
      Nat.Prime r → 7 ≤ r → ∃ t, PlanarCycles.InT t ∧ PlanarCycles.Minimum t r ∧ PlanarCycles.QMinimum t r := by
  sorry

theorem PlanarCycles.prime_realization_scaled :
    ∀ {r : ℕ},
      Nat.Prime r →
        7 ≤ r →
          ∃ t,
            PlanarCycles.InT t ∧
              PlanarCycles.Minimum t r ∧
                PlanarCycles.QMinimum t r ∧
                  ∀ (u : ℕ),
                    0 < u →
                      PlanarCycles.Minimum (u ^ 2 * t) r ∧
                        PlanarCycles.QMinimum (u ^ 2 * t) r ∧ (Odd u → PlanarCycles.InT (u ^ 2 * t)) := by
  sorry

theorem PlanarCycles.three_squares_three_mod_eight :
    ∀ {D : ℕ}, D % 8 = 3 → ∃ a b c, a ^ 2 + b ^ 2 + c ^ 2 = ↑D := by
  sorry

theorem PlanarCycles.produce_frame :
    ∀ {r d P : ℕ},
      Nat.Prime r →
        7 ≤ r →
          0 < d →
            d ≤ 7 →
              d < r →
                d * r % 8 = 3 →
                  ∀ (n : PlanarCycles.Vec),
                    PlanarCycles.sq n = ↑d * ↑r →
                      Nat.Prime P →
                        r < P →
                          P % 3 = 2 →
                            (∃ z, ↑P ∣ z ^ 2 + ↑d * ↑r) →
                              ∃ E,
                                (∃ e, PlanarCycles.Frame ((r - d) / 2) ((r + d) / 4) E n e) ∧
                                  PlanarCycles.SmallPrimeCondition r E ∧
                                    PlanarCycles.InT (((r + d) / 4) ^ 2 * E) ∧ padicValNat P (((r + d) / 4) ^ 2 * E) = 1 := by
  sorry

theorem PlanarCycles.criterion :
    ∀ {t : ℕ}, t % 4 = 2 → (PlanarCycles.ExistsWalk t ↔ ∃ a b c, PlanarCycles.Triple t a b c) := by
  sorry

theorem PlanarCycles.strict_criterion :
    ∀ {t : ℕ},
      PlanarCycles.InT t → (PlanarCycles.ExistsWalk t ↔ ∃ L, PlanarCycles.Walk t L ∧ L.length < t) := by
  sorry

theorem PlanarCycles.no_walk_twice_prime :
    ∀ {m : ℕ}, Nat.Prime m → PlanarCycles.InT (2 * m) → ¬PlanarCycles.ExistsWalk (2 * m) := by
  sorry

theorem PlanarCycles.unbounded_nonexistence :
    ∀ (N : ℕ),
      ∃ m, N < 2 * m ∧ Nat.Prime m ∧ PlanarCycles.InT (2 * m) ∧ ¬PlanarCycles.ExistsWalk (2 * m) := by
  sorry

theorem PlanarCycles.seven_le_length :
    ∀ {t : ℕ},
      PlanarCycles.InT t → ∀ {L : List PlanarCycles.Vec}, PlanarCycles.Walk t L → 7 ≤ L.length := by
  sorry

theorem PlanarCycles.minimum_ninety :
    PlanarCycles.Minimum 90 7 := by
  sorry

theorem PlanarCycles.rational_seven_le :
    ∀ {t : ℕ},
      PlanarCycles.InT t → ∀ {L : List PlanarCycles.QVec}, PlanarCycles.QWalk t L → 7 ≤ L.length := by
  sorry

end