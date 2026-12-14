import FourierInverse8Coeff
import Mathlib.MeasureTheory.Integral.Prod

/-! §9. A uniform mass bound for the mixing measure of the multiplier. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def mass (l y : ℝ) := (1+|l|)/(1+rad l) * rad l ^ (1-y)

lemma rad_pos (l : ℝ) : 0 < rad l := exp_pos _

lemma mass_nonneg (l y : ℝ) : 0 ≤ mass l y := by
  have := rad_pos l
  unfold mass
  positivity

lemma mass_cont (l : ℝ) : Continuous (mass l) := by
  unfold mass
  exact continuous_const.mul (Continuous.rpow continuous_const (by fun_prop)
    (fun _ => Or.inl (rad_pos l).ne'))

lemma mass_total (l : ℝ) : ∫ y in Set.Ioc (0:ℝ) 1, mass l y ≤ 2 := by
  have hr := rad_pos l
  have he : ∫ y in Set.Ioc (0:ℝ) 1, mass l y =
      (1+|l|)/(1+rad l) * mean (rad l) 1 := by
    rw [←intervalIntegral.integral_of_le zero_le_one]
    simp only [mass,mean,one_rpow,mul_one,intervalIntegral.integral_const_mul]
  have hb : mean (rad l) 1 ≤ 1 + rad l := by
    have hc : Continuous (fun y : ℝ => rad l ^ (1-y)) :=
      Continuous.rpow continuous_const (by fun_prop) (fun _ => Or.inl hr.ne')
    have hi := intervalIntegral.integral_mono_on (μ:=volume) (a:=(0:ℝ)) (b:=1) zero_le_one
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (c:=1+rad l))
      (fun t ht => by
        apply (rpow_le_rpow hr.le (show rad l ≤ 1+rad l by linarith) (sub_nonneg.mpr ht.2)).trans
        simpa using (rpow_le_rpow_of_exponent_le (show 1 ≤ 1+rad l by linarith)
          (show 1-t ≤ 1 by linarith [ht.1])))
    simpa [mean] using hi
  have ha : |l| * mean (rad l) 1 ≤ 1 + rad l := by
    have h := mean_identity hr zero_lt_one
    rw [log_one,show log (rad l) = -2*l by rw [rad,log_exp]] at h
    rcases le_total 0 l with h0|h0
    · rw [abs_of_nonneg h0];linarith
    · rw [abs_of_nonpos h0];linarith
  rw [he,div_mul_eq_mul_div,(div_le_iff₀ (by positivity))]
  linarith

#print axioms mass_total
end Trinomial.LogMultiplier
