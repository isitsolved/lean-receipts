import RValuation
import RProduct

/-!
# The full polynomial class

The (i,j) entry is the coefficient in degree i+j+1 of the unshifted
product. This is exactly the shift in Part O. The theorem on the original
conjecture displays the product, the coefficient and the matrix explicitly.
-/
namespace FiveHan

open Polynomial
open scoped Topology PowerSeries.WithPiTopology
noncomputable section

def H (ρ : Polynomial ℤ) (n : ℕ) : ℤ := (hankel (g ρ) n).det

/-- Indicator for the upper valuation, with order zero excluded. -/
def upper (ρ : Polynomial ℤ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else if padicValInt 2 (H ρ n) = n then 1 else 0

theorem admissible_target : target.coeff 0 = 1 ∧
    ∀ k, target.coeff k ≡ target.coeff k [ZMOD 8] := by
  refine ⟨?_, fun _ => Int.ModEq.refl _⟩
  rw [target_coeff]
  decide

variable (ρ : Polynomial ℤ) (h0 : ρ.coeff 0 = 1)
    (hc : ∀ k, ρ.coeff k ≡ target.coeff k [ZMOD 8])

include h0 hc

theorem two_bit_residue (n : ℕ) (hn : 1 ≤ n) :
    H ρ n ≡ (2:ℤ)^(n-1) * (-1:ℤ)^(n*(n-1)/2) * D n [ZMOD (2:ℤ)^(n+1)] :=
  residue_of_digit (product_digit ρ h0 hc) n hn

theorem exact_valuation (n : ℕ) (hn : 1 ≤ n) :
    H ρ n ≠ 0 ∧ padicValInt 2 (H ρ n) = n - 1 + extra n :=
  exact_of_digit (product_digit ρ h0 hc) n hn

theorem upper_eq : upper ρ = extra := by
  funext n
  by_cases hn : n = 0
  · subst n
    simp [upper, extra, D]
  · have e := (exact_valuation ρ h0 hc n (by omega)).2
    rw [upper, if_neg hn, e]
    unfold extra
    split <;> split <;> omega

theorem not_ultimately_periodic :
    ¬ ∃ p N : ℕ, 0 < p ∧ ∀ n ≥ N, upper ρ (n+p) = upper ρ n := by
  rw [upper_eq ρ h0 hc]
  exact extra_nonperiodic

omit h0 hc in
/-- The conjecture as stated in the concluding list, including nonvanishing. -/
theorem conjecture_2_22 (ρ : Polynomial ℤ) (h₀ : ρ.coeff 0 = 1)
    (hρ : ∀ k, ρ.coeff k ≡ (1 - 3*X - X^2 + X^3 + X^4 : Polynomial ℤ).coeff k [ZMOD 8])
    (n : ℕ) (hn : 1 ≤ n) :
    let G := ∏' j : ℕ, (↑(ρ.comp (X^(5^j))) : PowerSeries ℤ)
    let d := (Matrix.of fun i j : Fin n => PowerSeries.coeff (i.val+j.val+1) G).det
    d ≠ 0 ∧ n - 1 ≤ padicValInt 2 d ∧ padicValInt 2 d ≤ n := by
  change H ρ n ≠ 0 ∧ n - 1 ≤ padicValInt 2 (H ρ n) ∧ padicValInt 2 (H ρ n) ≤ n
  obtain ⟨hne, hv⟩ := exact_valuation ρ h₀ hρ n hn
  rw [hv]
  refine ⟨hne, ?_⟩
  unfold extra
  split <;> omega

end
end FiveHan
