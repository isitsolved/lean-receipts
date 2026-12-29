import BesselCut
import BesselFull

/-! # Identification of the factorial-scaled bivariate coefficients

Combining the identity below with the strict coefficient-row theorem gives
the statement for the quotient itself, with no bounds on the order or parameter.
-/
namespace BesselGeneral.Bivariate
open Finset MvPowerSeries
noncomputable section
set_option maxHeartbeats 900000

private theorem triangle_sum (f : ℕ → ℕ → ℝ) (N : ℕ)
    (h : ∀ i j, N < i+j → f i j = 0) :
    (∑ i ∈ range (N+1), ∑ j ∈ range (N+1), f i j) =
      ∑ M ∈ range (N+1), ∑ i ∈ range (M+1), f i (M-i) := by
  have he : ∀ M ∈ range (N+1),
      (∑ i ∈ range (M+1), f i (M-i)) =
      ∑ i ∈ range (N+1), if i ≤ M then f i (M-i) else 0 := by
    intro M hM
    rw [mem_range] at hM
    rw [← sum_subset (range_subset_range.mpr (show M+1 ≤ N+1 by omega))
      (fun i _ hne => if_neg (show ¬ i ≤ M by rw [mem_range] at hne; omega))]
    exact sum_congr rfl fun i hi => (if_pos (show i ≤ M by rw [mem_range] at hi; omega)).symm
  rw [sum_congr rfl he, sum_comm (s := range (N+1)) (t := range (N+1))
    (f := fun M i => if i ≤ M then f i (M-i) else 0)]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have hh := sum_range_add (fun M => if i ≤ M then f i (M-i) else 0) i (N-i+1)
  rw [show i+(N-i+1) = N+1 by omega] at hh
  rw [hh, sum_eq_zero (s := range i)
    (fun M hM => if_neg (show ¬ i ≤ M by rw [mem_range] at hM; omega)), zero_add]
  simp only [Nat.le_add_right, if_true, Nat.add_sub_cancel_left]
  exact (sum_subset (range_subset_range.mpr (show N-i+1 ≤ N+1 by omega))
    (fun j _ hj => h i j (by rw [mem_range] at hj; omega))).symm

/-- At every bidegree with total degree 2N, the power series quotient gives the row. -/
theorem coeff_quotient (p : Param) {a b N : ℕ} (hab : a+b = 2*N) :
    coeff (idx a b) (quotient p) = (row p N).coeff a := by
  rw [quotient_double p hab, triangle_sum _ N (fun _ _ h => part_zero p hab h), row,
    ← Polynomial.lcoeff_apply, map_sum]
  refine sum_congr rfl fun M hM => ?_
  rw [mul_sum, mul_sum, map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [part_eval p hab (by rw [mem_range] at hM; omega) (by rw [mem_range] at hi; omega),
    Polynomial.lcoeff_apply, Polynomial.coeff_C_mul,
    mul_left_comm _ (Polynomial.C _), Polynomial.coeff_C_mul,
    Polynomial.coeff_mul_X_pow', Polynomial.coeff_one_add_X_pow]
  ring

theorem scaled_eq_entry (p : Param) (N i : ℕ) (hi : i ≤ 2*N) :
    scaled p N i = entry p N i := by
  rw [scaled, entry, coeff_quotient p (show i + (2*N-i) = 2*N by omega)]

/-- Strict log-concavity at every interior index for every real ν > −1/2. -/
theorem strict_bessel_quotient (ν : ℝ) (hν : -(1:ℝ)/2 < ν)
    (N i : ℕ) (hl : 1 ≤ i) (hr : i < 2*N) :
    let p : Param := ⟨ν+1, by linarith⟩
    scaled p N (i-1) * scaled p N (i+1) < scaled p N i ^ 2 := by
  let p : Param := ⟨ν+1, by linarith⟩
  change scaled p N (i-1) * scaled p N (i+1) < scaled p N i ^ 2
  rw [scaled_eq_entry _ _ _ (by omega), scaled_eq_entry _ _ _ (by omega),
      scaled_eq_entry _ _ _ (by omega)]
  exact all_strict p N i hl hr

end
end BesselGeneral.Bivariate
#print axioms BesselGeneral.Bivariate.coeff_quotient
#print axioms BesselGeneral.Bivariate.strict_bessel_quotient
