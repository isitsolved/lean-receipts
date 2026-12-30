import RResult
import RCount
import RSharp
import RExtrema
import RDiscrepancy
import RDensity

/-!
# A two-bit law for shifted Hankel determinants in base five

Guo-Niu Han, arXiv:2612.42464v1, concluding Conjecture 2.22 (O1), p. 270.
The original statement is `conjecture_2_22` in RResult. Here the digit
recurrences also give the exact frequency of orders at the upper bound.
-/
namespace FiveHan

open scoped BigOperators

noncomputable section

variable (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1)
    (hc : ∀ k, ρ.coeff k ≡ target.coeff k [ZMOD 8])

include h0 hc

/-- There are exactly (5^k - 2^k)/3 upper orders in the interval [1, 5^k]. -/
theorem count_powers (k : ℕ) :
    3 * (∑ i ∈ Finset.range (5^k+1), upper ρ i) + 2^k = 5^k := by
  rw [upper_eq ρ h0 hc, Finset.sum_range_succ, extra_pow, add_zero]
  exact count_pow k

/-- A uniform discrepancy bound below any power of five. -/
theorem discrepancy (N k : ℕ) (hN : N < 5^k) :
    3 * (∑ i ∈ Finset.range N, upper ρ i) + 8 ≤ N + 8 * 2^k ∧
    N + 8 ≤ 3 * (∑ i ∈ Finset.range N, upper ρ i) + 8 * 2^k := by
  rw [upper_eq ρ h0 hc]
  exact discrepancy_of count_five N k hN

/-- Sharp lower and upper deviations for positive orders strictly below N.
The final two equalities give witnesses at 5^k-1 and (5^k+1)/2. -/
theorem sharp_discrepancy (k : ℕ) (hk : 2 ≤ k) :
    let T := fun N => ∑ i ∈ Finset.range N, upper ρ i
    (∀ N < 5^k, N + 1 ≤ 3 * T N + 2^k ∧ 3 * T N + 2 ≤ N + 2^k) ∧
    3 * T (5^k-1) + 2^k = 5^k ∧
    3 * T ((5^k+1)/2) + 2 = (5^k+1)/2 + 2^k := by
  simp only [upper_eq ρ h0 hc]
  exact ⟨fun N hn => sharp_bound N k hk hn, sharp_lower k hk, sharp_upper k hk⟩

/-- The positive orders for which the valuation equals n have natural density 1/3. -/
theorem upper_density :
    Filter.Tendsto
      (fun N : ℕ => ((∑ i ∈ Finset.range N, upper ρ i : ℕ) : ℝ) / (N : ℝ))
      Filter.atTop (nhds ((1:ℝ)/3)) := by
  simp only [upper_eq ρ h0 hc]
  exact density_of (discrepancy_of count_five)

end

#print axioms FiveHan.conjecture_2_22
#print axioms FiveHan.two_bit_residue
#print axioms FiveHan.exact_valuation
#print axioms FiveHan.not_ultimately_periodic
#print axioms FiveHan.count_powers
#print axioms FiveHan.discrepancy
#print axioms FiveHan.sharp_discrepancy
#print axioms FiveHan.upper_density
#print axioms FiveHan.product_hasProd
#print axioms FiveHan.admissible_target

end FiveHan
