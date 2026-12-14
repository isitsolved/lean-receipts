import FourierInverse8Mean
import FourierInverse8Rec

/-! §9. The angular multiplier as an integral of individual layers. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

local notation "μ₀" => volume.restrict (Set.Ioc (0:ℝ) 1)

lemma mass_integrable (l : ℝ) : Integrable (mass l) μ₀ := (mass_cont l).integrableOn_Ioc

lemma mix (l : ℝ) (H : ℕ) (x : Tor) :
    ∫ y, (mass l y:ℂ) * layer H y x ∂μ₀ = angular l H x / (2 * phase x) := by
  let v := (1+|l|)/(1+rad l)
  let d := distSq (phase x)
  have he : (fun y => (mass l y:ℂ)*layer H y x) = (fun y =>
      ((phase x-1)^H * (v:ℂ)) * ((rad l ^ (1-y) * d^y : ℝ):ℂ)) := by
    funext y
    unfold mass layer v d
    push_cast
    ring
  rw [he,integral_const_mul,integral_complex_ofReal,←intervalIntegral.integral_of_le zero_le_one]
  change _ * (mean (rad l) d:ℂ) = mult l H (phase x) / _
  have hp : phase x ≠ 0 := norm_ne_zero_iff.mp (by simp)
  rw [eq_div_iff (mul_ne_zero (by norm_num) hp)]
  unfold mult v d
  push_cast
  ring

lemma mix_integrable (l : ℝ) (H : ℕ) (n : ℤ) :
    Integrable (Function.uncurry (fun (x : Tor) (y : ℝ) =>
      (mass l y:ℂ) * (fourier (-(n-1)) x * layer H y x)))
      (haarAddCircle.prod μ₀) := by
  have hμ : ∀ᵐ p : Tor × ℝ ∂(haarAddCircle.prod μ₀), p.2 ∈ Set.Ioc (0:ℝ) 1 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
  apply Integrable.mono' (((mass_integrable l).mul_const ((2:ℝ)^H*4)).comp_snd haarAddCircle)
  · apply Measurable.aestronglyMeasurable
    have hs : Measurable (fun p : Tor × ℝ => mass l p.2) :=
      (mass_cont l).measurable.comp measurable_snd
    have hd : Measurable (fun p : Tor × ℝ => distSq (phase p.1) ^ p.2) :=
      (show Continuous (fun p : Tor × ℝ => distSq (phase p.1)) by
        unfold distSq phase;fun_prop).measurable.pow measurable_snd
    unfold Function.uncurry layer
    apply Measurable.mul (Complex.continuous_ofReal.measurable.comp hs)
    apply Measurable.mul (by fun_prop)
    exact Measurable.mul (by unfold phase;fun_prop) (Complex.continuous_ofReal.measurable.comp hd)
  filter_upwards [hμ] with p hp
  simp only [Function.uncurry,norm_mul,norm_fourier,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (mass_nonneg _ _)]
  exact mul_le_mul_of_nonneg_left (layer_bound H hp.1.le hp.2 _) (mass_nonneg _ _)

lemma mix_coeff (l : ℝ) (H : ℕ) (n : ℤ) :
    coeff l H n = 2 * ∫ y, (mass l y:ℂ) * lc H y (n-1) ∂μ₀ := by
  let F := fun (x : Tor) (y : ℝ) => (mass l y:ℂ) *
    (fourier (-(n-1)) x * layer H y x)
  have hf (x : Tor) : 2 * ∫ y, F x y ∂μ₀ = fourier (-n) x * angular l H x := by
    unfold F
    simp_rw [mul_left_comm (mass l _:ℂ)]
    rw [integral_const_mul,mix,show -(n-1) = -n + 1 by ring,fourier_add]
    change 2 * (fourier (-n) x * phase x * _) = _
    have hp : phase x ≠ 0 := norm_ne_zero_iff.mp (by simp)
    field_simp
  have hg (y : ℝ) : ∫ x, F x y ∂haarAddCircle = (mass l y:ℂ)*lc H y (n-1) := by
    unfold F;rw [integral_const_mul];rfl
  rw [coeff,fourierCoeff]
  simp only [smul_eq_mul,←hf,integral_const_mul]
  rw [integral_integral_swap (f:=F) (mix_integrable l H n)]
  simp only [hg]

#print axioms mix_coeff
end Trinomial.LogMultiplier
