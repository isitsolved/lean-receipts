import Localisation_II_Position_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace
namespace LocalisationII.Scatter.Line

variable {W : ℤ → ℝ} {K : ℝ}

/-! Passing from bounded observables to the extended second moment. -/

theorem X_moment {r : ℝ} (hr : 0 ≤ r) (z : States) :
    ENNReal.ofReal (‖X hr z‖^2) ≤ secondMoment z := by
  rw [sq_norm, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (sq_sum _), secondMoment]
  apply tsum_le_tsum
  intro j
  dsimp only
  apply ENNReal.ofReal_le_ofReal
  rw [X_at,norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  have h := pow_le_pow_left₀ (show 0 ≤ clip r j from le_min (abs_nonneg _) hr)
    (min_le_left |(j:ℝ)| r) 2
  rw [sq_abs] at h
  exact mul_le_mul_of_nonneg_right h (sq_nonneg _)

theorem all_clips {D : ℝ} (z : States) (h : ∀ r, ∀ hr : 0 ≤ r, ‖X hr z‖ ≤ D) :
    secondMoment z ≤ ENNReal.ofReal (D^2) := by
  rw [secondMoment, tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let r := ∑ i ∈ S, |(i:ℝ)|
  have hr : 0 ≤ r := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hs := sum_le_tsum (f := fun i : ℤ => ENNReal.ofReal (‖X hr z i‖^2)) S
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (sq_sum _), ← sq_norm] at hs
  refine le_trans (le_of_eq ?_) (hs.trans
    (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (h r hr) 2)))
  apply Finset.sum_congr rfl
  intro i hi
  have h' : |(i:ℝ)| ≤ r :=
    Finset.single_le_sum (f := fun j : ℤ => |(j:ℝ)|) (fun _ _ => abs_nonneg _) hi
  rw [X_at,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,clip,min_eq_left h',sq_abs]

theorem moment_upper (hw : ∀ j, |W j| ≤ K) (z : States) (hz : secondMoment z ≠ ∞) (t : ℝ) :
    secondMoment (U (H hw) t z) ≤
      ENNReal.ofReal ((Real.sqrt (secondMoment z).toReal + 2 * ‖z‖ * |t|)^2) := by
  apply all_clips
  intro r hr
  have h := ENNReal.toReal_mono hz (X_moment hr z)
  rw [ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact (clip_motion hw hr z t).trans (add_le_add (Real.le_sqrt_of_sq_le h) le_rfl)

theorem ballistic_upper (hw : ∀ j, |W j| ≤ K) (z : States) (hz : secondMoment z ≠ ∞)
    {t : ℝ} (ht : 1 ≤ |t|) :
    secondMoment (U (H hw) t z) ≤
      ENNReal.ofReal ((Real.sqrt (secondMoment z).toReal + 2 * ‖z‖)^2 * t^2) := by
  refine (moment_upper hw z hz t).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← sq_abs t, ← mul_pow, add_mul]
  exact pow_le_pow_left₀ (by positivity)
    (add_le_add (le_mul_of_one_le_right (Real.sqrt_nonneg _) ht) le_rfl) 2

theorem large_time : ∀ᶠ t in cocompact ℝ, 1 ≤ |t| := by
  rw [cocompact_eq_atBot_atTop, eventually_sup]
  exact ⟨tendsto_abs_atBot_atTop.eventually (eventually_ge_atTop _),
    tendsto_abs_atTop_atTop.eventually (eventually_ge_atTop _)⟩

end LocalisationII.Scatter.Line
