module

public import Mathlib

/-! Challenge for Palomar: the statements of the main theorems with `sorry`, importing only Mathlib.
Drafted by isitsolved.com from `#check` output of receipt 85ebeda5005d; check that it elaborates and says exactly what you mean. -/

@[expose] public section

-- Copy these definitions here exactly as the project states them (Comparator compares constants, not names):
--   Erdos824Primitive.ProductOfTwoDistinctPrimes

theorem Erdos824Primitive.rectangle_parameters :
    ∀ {A B C D : ℕ},
      0 < A →
        A < B →
          A < C →
            A * D = B * C →
              ∃ s t u v, 0 < s ∧ 0 < u ∧ s < t ∧ u < v ∧ u.Coprime v ∧ A = s * u ∧ B = s * v ∧ C = t * u ∧ D = t * v := by
  sorry

theorem Erdos824Primitive.rectangle_gap :
    ∀ {s t u v P Q R T : ℕ},
      s ≤ t → u ≤ v → P + 1 = s * u → Q + 1 = s * v → R + 1 = t * u → T + 1 = t * v → Q * R = P * T + (t - s) * (v - u) := by
  sorry

theorem Erdos824Primitive.semiprime_counting_parameters :
    ∀ {a b : ℕ},
      Erdos824Primitive.ProductOfTwoDistinctPrimes a →
        Erdos824Primitive.ProductOfTwoDistinctPrimes b →
          a < b →
            (ArithmeticFunction.sigma 1) a = (ArithmeticFunction.sigma 1) b →
              ∃ s u d e,
                0 < s ∧
                  0 < u ∧
                    0 < d ∧
                      0 < e ∧
                        d * e = b - a ∧
                          (s * u - 1) ^ 2 ≤ a ∧
                            a = (s * u - 1) * ((s + d) * (u + e) - 1) ∧ b = (s * (u + e) - 1) * ((s + d) * u - 1) := by
  sorry

theorem Erdos824Primitive.two_stage_collision_bound :
    ∀ {ι : Type u_1} {κ : Type u_2} (S : Finset ι) (V : Finset κ) (d : ι → ℕ)
      (c : κ → ℕ),
      2 * ↑S.card ≤ ∑ i ∈ S, ↑(d i) →
        2 * ↑V.card ≤ ∑ j ∈ V, ↑(c j) →
          ∑ i ∈ S, ↑(d i) * (↑(d i) - 1) / 2 = ∑ j ∈ V, ↑(c j) →
            (∑ i ∈ S, ↑(d i)) ^ 4 ≤ 64 * ↑S.card ^ 2 * ↑V.card * ∑ j ∈ V, ↑(c j) * (↑(c j) - 1) / 2 := by
  sorry

theorem Erdos824Primitive.odd_gap_bound_of_semiprimes :
    ∀ {a b : ℕ},
      Erdos824Primitive.ProductOfTwoDistinctPrimes a →
        Erdos824Primitive.ProductOfTwoDistinctPrimes b →
          a < b → (ArithmeticFunction.sigma 1) a = (ArithmeticFunction.sigma 1) b → (b - a) % 2 = 1 → b ≤ 9 * (b - a) + 6 := by
  sorry

theorem Erdos824Primitive.unique_consecutive_semiprimes :
    ∀ {a b : ℕ},
      Erdos824Primitive.ProductOfTwoDistinctPrimes a →
        Erdos824Primitive.ProductOfTwoDistinctPrimes b →
          (ArithmeticFunction.sigma 1) a = (ArithmeticFunction.sigma 1) b → b = a + 1 → a = 14 ∧ b = 15 := by
  sorry

end