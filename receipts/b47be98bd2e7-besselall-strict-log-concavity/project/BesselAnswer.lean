import BesselQuotient
import BesselMargin

/-! # The explicit statement for the two-variable quotient

This file states the result entirely in terms of the two-indeterminate
formal series with the factorial and rising-product coefficients.
-/
namespace BesselAnswer
open Finset MvPowerSeries BesselGeneral BesselGeneral.Bivariate
noncomputable section
set_option maxHeartbeats 1200000

/-- Kν(Y) = ∑ (-1)^m Y^(2m)/(m! (ν+1)_m) as a formal series. -/
def normalizedBessel (ν : ℝ) (Y : MvPowerSeries (Fin 2) ℝ) :=
  PowerSeries.subst (Y^2) (PowerSeries.mk fun m : ℕ =>
    (-1:ℝ)^m / (m.factorial * ∏ h ∈ range m, (ν+1+h)))

/-- Factorial-weighted coefficient of Z^i W^(2N−i). -/
def A (ν : ℝ) (N i : ℕ) : ℝ :=
  let z : Series := X 0
  let w : Series := X 1
  (i.factorial:ℝ) * (2*N-i).factorial *
    coeff (Finsupp.single 0 i + Finsupp.single 1 (2*N-i))
      (normalizedBessel ν z * normalizedBessel ν w * (normalizedBessel ν (z+w))⁻¹)

def param (ν : ℝ) (hν : -(1:ℝ)/2 < ν) : Param := ⟨ν+1, by linarith⟩

theorem normalizedBessel_eq (ν : ℝ) (hν : -(1:ℝ)/2 < ν) (Y : Series) :
    normalizedBessel ν Y = normK (param ν hν) Y := by
  have e : (fun m : ℕ => (-1:ℝ)^m / (m.factorial * ∏ h ∈ range m, (ν+1+h))) =
      kap (param ν hν) 0 := by
    funext m
    rw [kap_explicit]
    simp [param]
  rw [normalizedBessel, e]
  rfl

theorem A_eq (ν : ℝ) (hν : -(1:ℝ)/2 < ν) (N i : ℕ) (hi : i ≤ 2*N) :
    A ν N i = entry (param ν hν) N i := by
  rw [← scaled_eq_entry _ _ _ hi]
  unfold A
  simp only [normalizedBessel_eq ν hν]
  rfl

/-- The zeroth row consists of the single number 1. -/
theorem degree_zero (ν : ℝ) (hν : -(1:ℝ)/2 < ν) : A ν 0 0 = 1 := by
  rw [A_eq ν hν _ _ (by omega)]
  have he : ei (param ν hν) 0 = 1 := by
    rw [ei, PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_inv,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, K, PowerSeries.coeff_mk, kap_zero, inv_one]
  simp [entry, row, he, kap_zero]

private theorem support (p : Param) (N i : ℕ) (hN : 1 ≤ N) :
    (row p N).coeff i ≠ 0 ↔ 1 ≤ i ∧ i < 2*N := by
  rw [row_eq, GammaULC.coeff_ne_iff _ (gg_nonneg p N)]
  constructor
  · rintro ⟨k, _, h1, h2, hk⟩
    rw [gg_ne] at hk
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨1, by omega, h1, by omega, (gg_ne p).mpr ⟨hN,Or.inl le_rfl⟩⟩

/-- For N positive, both endpoint entries vanish. -/
theorem endpoints (ν : ℝ) (hν : -(1:ℝ)/2 < ν) (N : ℕ) (hN : 1 ≤ N) :
    A ν N 0 = 0 ∧ A ν N (2*N) = 0 := by
  have e (i : ℕ) (hi : i ≤ 2*N) (hz : ¬ (1 ≤ i ∧ i < 2*N)) : A ν N i = 0 := by
    have he := not_ne_iff.mp (mt (support (param ν hν) N i hN).mp hz)
    rw [A_eq _ hν _ _ hi, entry, he, mul_zero]
  exact ⟨e 0 (by omega) (by omega), e (2*N) le_rfl (by omega)⟩

/-- Each interior entry is positive. -/
theorem interior_positive (ν : ℝ) (hν : -(1:ℝ)/2 < ν)
    (N i : ℕ) (hl : 1 ≤ i) (hr : i < 2*N) : 0 < A ν N i := by
  let p := param ν hν
  have hr0 : 0 ≤ (row p N).coeff i := by
    rw [row_eq, GammaULC.coeff_gammaPoly]
    exact sum_nonneg fun k _ => mul_nonneg (gg_nonneg p N k) (by split_ifs <;> positivity)
  have hpos := lt_of_le_of_ne hr0 (Ne.symm ((support p N i (by omega)).mpr ⟨hl,hr⟩))
  rw [A_eq ν hν _ _ hr.le, entry]
  exact mul_pos (by positivity) hpos

/-- Strict log-concavity, with every factor and variable as in the question. -/
theorem strict_log_concavity (ν : ℝ) (hν : -(1:ℝ)/2 < ν)
    (N i : ℕ) (hl : 1 ≤ i) (hr : i < 2*N) :
    A ν N (i-1) * A ν N (i+1) < A ν N i ^ 2 := by
  rw [A_eq ν hν _ _ (by omega), A_eq ν hν _ _ (by omega), A_eq ν hν _ _ hr.le]
  exact all_strict _ _ _ hl hr

/-- A lower bound for the log-concavity gap in terms of the first interior entry. -/
theorem determinant_bound (ν : ℝ) (hν : -(1:ℝ)/2 < ν)
    (N i : ℕ) (hl : 1 ≤ i) (hr : i < 2*N) :
    let b := max i (2*N-i)
    ((b:ℝ)*(b+1)/((2*(N:ℝ))*(2*N-1))) * A ν N 1 ^ 2 ≤
       A ν N i ^ 2 - A ν N (i-1) * A ν N (i+1) := by
  rw [A_eq ν hν _ _ (by omega), A_eq ν hν _ _ hr.le,
    A_eq ν hν _ _ (by omega), A_eq ν hν _ _ (by omega)]
  exact quantitative _ N i hl hr

end
end BesselAnswer
#print axioms BesselAnswer.A_eq
#print axioms BesselAnswer.degree_zero
#print axioms BesselAnswer.endpoints
#print axioms BesselAnswer.interior_positive
#print axioms BesselAnswer.strict_log_concavity
#print axioms BesselAnswer.determinant_bound
