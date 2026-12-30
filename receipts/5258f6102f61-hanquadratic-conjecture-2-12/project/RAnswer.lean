import RResult
import RTwo
import RLarge

/-!
# The shifted binary product with multiplier 1 + 2X + cX²

Guo-Niu Han, arXiv:2612.42464v1, concluding list, Part E, Conjecture 2.12.
The shift by X is part of the statement. The parameter extension concerns
the two isolated values 2, 3 and the entire real ray starting at 4.
-/
namespace BinaryHan

def RangeOK (c : ℝ) : Prop := c = 2 ∨ c = 3 ∨ 4 ≤ c

lemma RangeOK.gt_one {c : ℝ} (hc : RangeOK c) : 1 < c := by
  rcases hc with h|h|h <;> linarith

theorem all_laws {c : ℝ} (hc : RangeOK c) : ∃ w b, Laws c w b := by
  rcases hc with rfl|rfl|h
  · exact laws_two
  · exact laws_three
  · exact laws_large h

theorem nonvanishing {c : ℝ} (hc : RangeOK c) (n : ℕ) (hn : 2 ≤ n) :
    hankel c n ≠ 0 := by
  obtain ⟨w,b,h⟩ := all_laws hc
  exact jacobi_nonzero hc.gt_one (product_moments c) h n hn

theorem even_sign {c : ℝ} (hc : RangeOK c) (m : ℕ) (hm : 1 ≤ m) :
    0 < (-1 : ℝ)^m * hankel c (2*m) := by
  obtain ⟨w,b,h⟩ := all_laws hc
  exact jacobi_even_sign hc.gt_one (product_moments c) h m hm

theorem odd_sign {c : ℝ} (hc : RangeOK c) (m : ℕ) (hm : 1 ≤ m) :
    0 < (-1 : ℝ)^(m + popcount m) * hankel c (2*m+1) := by
  obtain ⟨w,b,h⟩ := all_laws hc
  exact jacobi_odd_sign hc.gt_one (product_moments c) h m hm

theorem quotient_bound {c : ℝ} (hc : RangeOK c) (m : ℕ) (hm : 1 ≤ m) :
    hankel c (2*m+2) * hankel c (2*m) / (hankel c (2*m+1))^2 ≤ -(c-1) := by
  obtain ⟨w,b,h⟩ := all_laws hc
  exact jacobi_quotient hc.gt_one h m hm

open PowerSeries PowerSeries.WithPiTopology
open scoped PowerSeries.WithPiTopology

/-- Han's Conjecture 2.12 directly on the coefficients of the infinite product. -/
theorem conjecture_2_12 (c : ℤ) (hc : 2 ≤ c) (n : ℕ) (hn : 2 ≤ n) :
    (Matrix.of fun i j : Fin n =>
      coeff (i.val+j.val) (X * ∏' k : ℕ,
        ((1 : PowerSeries ℝ) + C (2 : ℝ) * X^(2^k) + C (c : ℝ) * X^(2^(k+1))))).det ≠ 0 := by
  have h : RangeOK (c : ℝ) := by
    rcases (show c = 2 ∨ c = 3 ∨ 4 ≤ c by omega) with a|a|a
    · left
      exact_mod_cast a
    · right; left
      exact_mod_cast a
    · right; right
      exact_mod_cast a
  exact nonvanishing h n hn

#print axioms BinaryHan.conjecture_2_12
#print axioms BinaryHan.binary_hasProd
#print axioms BinaryHan.nonvanishing
#print axioms BinaryHan.even_sign
#print axioms BinaryHan.odd_sign
#print axioms BinaryHan.quotient_bound

end BinaryHan
