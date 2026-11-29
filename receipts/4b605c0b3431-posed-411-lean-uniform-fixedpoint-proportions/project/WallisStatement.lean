import WallisLimit

open Finset Filter
open scoped Topology BigOperators

namespace WallisEncoding
noncomputable section
open Classical

def permutationsAtDefect (n m : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter (AtDefect m)

/-- The marked-point ratio is the uniform mean of the fixed-point proportions. -/
theorem expected_eq_perm_average (n m : ℕ) :
    expected n m =
      (∑ p ∈ permutationsAtDefect n m,
        ((univ.filter fun u : Fin n => p u = u).card : ℝ) / n) /
      (permutationsAtDefect n m).card := by
  let P := permutationsAtDefect n m
  have ht : target n m = P ×ˢ (univ : Finset (Fin n)) := by
    ext z
    simp [P,permutationsAtDefect,target]
  unfold expected
  rw [ht, card_product, card_univ, Fintype.card_fin, ← sum_indicator, Nat.cast_mul, sum_product, ← sum_div]
  simp only [fixed]
  rw [div_div, mul_comm (n : ℝ)]
  congr 1
  apply sum_congr rfl
  intro p hp
  convert sum_indicator (univ : Finset (Fin n)) (fun u => p u = u) using 1 <;> congr
  funext x
  by_cases h : p x = x <;> simp [h]
/-- The expectation stated entirely as a uniform average of fixed-point proportions. -/
theorem uniform_fixedPoint_proportions (m : ℕ) :
    Tendsto (fun n => (∑ p ∈ permutationsAtDefect n m,
        ((univ.filter fun u : Fin n => p u = u).card : ℝ) / n) /
      (permutationsAtDefect n m).card) atTop
      (𝓝 (∫ x in 0..Real.pi / 2, Real.sin x ^ (2*m+1))) := by
  simpa only [← expected_eq_perm_average] using erickson_problem_1_6 m

#print axioms uniform_fixedPoint_proportions
end
end WallisEncoding
