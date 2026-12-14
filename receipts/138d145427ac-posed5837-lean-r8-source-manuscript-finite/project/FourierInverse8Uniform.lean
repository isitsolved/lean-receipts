import FourierInverse8Mix
import FourierInverse8Decay
import FourierInverse8Window

/-! §9. Uniform coefficient bounds, moment cancellation and inversion
for the logarithmic multiplier, including the double root. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

local notation "μ₀" => volume.restrict (Set.Ioc (0:ℝ) 1)

def coeffCost (H m : ℕ) := 4 * layerCost H m

theorem coeff_decay (l : ℝ) (H m : ℕ) (hm : m ≤ H) (n : ℤ) :
    ‖coeff l H n‖ ≤ coeffCost H m / (1+|(n:ℝ)|)^m := by
  let B := layerCost H m / (1+|(n:ℝ)|)^m
  have hB : 0 ≤ B := by unfold B layerCost;positivity
  have hi : ‖∫ y, (mass l y:ℂ) * lc H y (n-1) ∂μ₀‖ ≤ ∫ y, mass l y * B ∂μ₀ := by
    apply norm_integral_le_of_norm_le ((mass_integrable l).mul_const B)
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (mass_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (lc_decay H m hm hy.1.le hy.2 n) (mass_nonneg _ _)
  rw [integral_mul_const] at hi
  rw [mix_coeff,norm_mul,Complex.norm_ofNat]
  apply (mul_le_mul_of_nonneg_left (hi.trans (mul_le_mul_of_nonneg_right
    (mass_total l) hB)) (by norm_num : (0:ℝ) ≤ 2)).trans
  exact le_of_eq (by unfold B coeffCost;ring)

lemma uniform_decay (l : ℝ) {H : ℕ} (hH : 2 ≤ H) :
    Decay l H (coeffCost H 2) (coeffCost H (H/2)) :=
  ⟨coeff_decay l H 2 hH,coeff_decay l H (H/2) (by omega)⟩

lemma summable_coeff (l : ℝ) {H : ℕ} (hH : 2 ≤ H) : Summable (coeff l H) :=
  summable_of_decay (b:=2) le_rfl (by unfold coeffCost layerCost;positivity)
    (coeff_decay l H 2 hH)

theorem vanishing_moments (l : ℝ) {H m : ℕ} (hm : m+2 ≤ H) :
    VanishingMoments.moments (h l H) m :=
  moments_of_decay (b:=H) (by omega) hm (by unfold coeffCost layerCost;positivity)
    (coeff_decay l H H le_rfl)

open Polynomial FiniteApplication VanishingMoments
theorem lemma1_uniform {p k N H n J : ℕ} {s : ℤ} {P : ℤ[X]} {μ R M E A F T : ℝ}
    (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k P)
    (hH : 8 ≤ H) (hn : H^2 ≤ n) (hj : 2*n ≤ J)
    (hm : 0 ≤ M) (he : 0 ≤ E)
    (h15 : ∀ i : ℕ, |RankWindow.fourier P R i|+|RankWindow.sample P R i| ≤ M*(1+i)^2)
    (h20 : ∀ i : ℕ, 1 ≤ i → i ≤ J →
      |RankWindow.normalized (RankWindow.fourier P R) (RankWindow.sample P R) μ i - (A+F/i)| ≤ E)
    (hc : |A|+|F| ≤ T) :
    |action μ H (RankWindow.sample P R) n| ≤
      (E*coeffCost H 2+windowCost (H/2-4) M T*(2/n)^(H/2-4)*coeffCost H (H/2))*
      (∑' j, weight j) :=
  trace_lemma1 hr ha hH hn hj hm he (uniform_decay μ (by omega)) h15 h20 hc

#print axioms uniform_decay
#print axioms summable_coeff
#print axioms vanishing_moments
#print axioms lemma1_uniform
end Trinomial.LogMultiplier
