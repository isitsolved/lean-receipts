import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.MvPowerSeries.Inverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases
import BesselResult

/-! # The bivariate Bessel quotient in the formal power series ring

No analytic convergence is needed. The two indeterminates have indices 0 and 1.
The one-variable series K p 0 has coefficient (-1)^m / (m! (p.val)_m).
Here it is evaluated on the square of its formal argument.
-/
namespace BesselGeneral
namespace Bivariate
open MvPowerSeries Finset
noncomputable section
set_option maxHeartbeats 750000

abbrev Series := MvPowerSeries (Fin 2) ℝ
abbrev Z : Series := X 0
abbrev W : Series := X 1

def idx (i j : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 j

@[simp] theorem idx_left (i j : ℕ) : idx i j 0 = i := by
  simp [idx]

@[simp] theorem idx_right (i j : ℕ) : idx i j 1 = j := by
  simp [idx]

theorem idx_eq {i j u v : ℕ} : idx i j = idx u v ↔ i = u ∧ j = v := by
  constructor
  · intro h
    exact ⟨by simpa using DFunLike.congr_fun h (0 : Fin 2),
      by simpa using DFunLike.congr_fun h (1 : Fin 2)⟩
  · rintro ⟨rfl,rfl⟩
    rfl

theorem idx_le {i j u v : ℕ} : idx i j ≤ idx u v ↔ i ≤ u ∧ j ≤ v := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨hi,hj⟩ a
    fin_cases a <;> simp [hi,hj]

theorem idx_sub (i j u v : ℕ) : idx i j - idx u v = idx (i-u) (j-v) := by
  ext a
  fin_cases a <;> simp

/-- Normalized series of order p.val − 1 at Y. -/
def normK (p : Param) (Y : Series) : Series :=
  PowerSeries.subst (Y^2) (K p 0)

/-- Kν(Z) Kν(W) / Kν(Z+W). -/
def quotient (p : Param) : Series := normK p Z * normK p W * (normK p (Z+W))⁻¹

/-- Actual bivariate coefficients, with the factorial normalization in Liu's question. -/
def scaled (p : Param) (N i : ℕ) : ℝ :=
  (i.factorial : ℝ) * (2*N-i).factorial * coeff (idx i (2*N-i)) (quotient p)

theorem normK_unit (p : Param) {Y : Series} (hY : constantCoeff Y = 0) :
    normK p Y * PowerSeries.subst (Y^2) ((K p 0)⁻¹) = 1 := by
  have hh : PowerSeries.HasSubst (Y^2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [hY])
  rw [normK, ← PowerSeries.subst_mul hh, K_mul_inv, ← PowerSeries.coe_substAlgHom hh, map_one]

theorem normK_inv (p : Param) {Y : Series} (hY : constantCoeff Y = 0) :
    (normK p Y)⁻¹ = PowerSeries.subst (Y^2) ((K p 0)⁻¹) := by
  have h := normK_unit p hY
  have hn : constantCoeff (normK p Y) ≠ 0 := by
    intro hz
    have hc := congrArg (constantCoeff (σ := Fin 2) (R := ℝ)) h
    simp [hz] at hc
  rw [MvPowerSeries.inv_eq_iff_mul_eq_one hn, mul_comm]
  exact h

theorem vars (i j : ℕ) :
    Z^i * W^j = monomial (idx i j) (1:ℝ) := by
  rw [X_pow_eq, X_pow_eq, monomial_mul_monomial, one_mul]
  rfl

theorem coeff_sum_pow (i j n : ℕ) :
    coeff (idx i j) ((Z+W)^n) = if i+j = n then (n.choose i:ℝ) else 0 := by
  rw [add_pow, map_sum]
  have he : ∀ m : ℕ, coeff (idx i j) (Z^m * W^(n-m) * (n.choose m : Series)) =
      if i = m ∧ j = n-m then (n.choose m : ℝ) else 0 := by
    intro m
    rw [← nsmul_eq_mul', map_nsmul, vars, coeff_monomial]
    simp only [idx_eq]
    split <;> simp
  simp_rw [he]
  rw [sum_eq_single i]
  · by_cases hi : i ≤ n
    · rw [if_congr (show i = i ∧ j = n-i ↔ i+j = n by omega) rfl rfl]
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hi)]
  · intro m _ h
    exact if_neg (fun r => h r.1.symm)
  · intro h
    rw [mem_range] at h
    simp [Nat.choose_eq_zero_of_lt (show n < i by omega)]

theorem coeff_sum_subst (F : PowerSeries ℝ) (i j m : ℕ) (he : i+j = 2*m) :
    coeff (idx i j) (PowerSeries.subst ((Z+W)^2) F) =
      PowerSeries.coeff m F * ((2*m).choose i : ℝ) := by
  have hh : PowerSeries.HasSubst ((Z+W)^2) :=
    PowerSeries.HasSubst.of_constantCoeff_zero (by simp [Z,W])
  rw [PowerSeries.coeff_subst hh, finsum_eq_single _ m]
  · rw [← pow_mul, coeff_sum_pow, if_pos he, smul_eq_mul]
  · intro l hl
    rw [← pow_mul, coeff_sum_pow, if_neg (show i+j ≠ 2*l by omega), smul_zero]

end
end Bivariate
end BesselGeneral
