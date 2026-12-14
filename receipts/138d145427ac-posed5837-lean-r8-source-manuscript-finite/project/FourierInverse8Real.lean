import FourierInverse8WindowScales
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! §9. Conjugation symmetry identifies the real sequence used in
inversion with the full Fourier coefficients of the multiplier. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

lemma character_neg (j : ℤ) (x : Tor) :
    fourier j (-x) = conj (fourier j x) := by
  rw [fourier_apply,fourier_apply,smul_neg,toCircle_neg,Circle.coe_inv_eq_conj]

lemma mult_conj (l : ℝ) (H : ℕ) (z : ℂ) : mult l H (conj z) = conj (mult l H z) := by
  have he : distSq (conj z) = distSq z := by
    unfold distSq
    rw [←map_one (conj : ℂ →+* ℂ),←map_sub,Complex.norm_conj,map_one]
  rw [mult,he,mult]
  simp only [map_mul,map_pow,map_sub,map_one,map_div₀,map_add,Complex.conj_ofReal,map_ofNat]

theorem real_coeff (l : ℝ) (H : ℕ) (n : ℤ) : (h l H n:ℂ) = coeff l H n := by
  apply Complex.conj_eq_iff_re.mp
  let F := fun x : Tor => fourier (-n) x * angular l H x
  have he (x : Tor) : conj (F x) = F (-x) := by
    simp only [F,map_mul,character_neg,angular,ContinuousMap.coe_mk,phase,mult_conj]
  change conj (∫ x, F x ∂haarAddCircle) = ∫ x, F x ∂haarAddCircle
  rw [←integral_conj]
  simp_rw [he]
  exact integral_neg_eq_self F _

theorem real_expansion (l : ℝ) {H : ℕ} (hH : 2 ≤ H) (x : Tor) :
    HasSum (fun j => (h l H j:ℂ) * fourier j x) (mult l H (phase x)) := by
  simp_rw [real_coeff]
  exact has_pointwise_sum_fourier_series_of_summable (f:=angular l H) (summable_coeff _ hH) x

#print axioms real_coeff
#print axioms real_expansion
end Trinomial.LogMultiplier
