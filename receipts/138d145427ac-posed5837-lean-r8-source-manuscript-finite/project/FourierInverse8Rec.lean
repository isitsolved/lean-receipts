import FourierInverse8ODE

/-! §9. Exact recurrence for the Fourier coefficients of each layer. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def lc (H : ℕ) (y : ℝ) (n : ℤ) := fourierCoeff (layer H y) n

lemma periodic_deriv {f g : Tor → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hd : ∀ t ∈ Set.Ioo (0:ℝ) 1, HasDerivAt (fun r : ℝ => f (r:Tor)) (g (t:Tor)) t) :
    ∫ x, g x ∂haarAddCircle = 0 := by
  have hc : Continuous (fun t : ℝ => (t:Tor)) := AddCircle.continuous_mk' _
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f:=fun r : ℝ => f (r:Tor)) (f':=fun r : ℝ => g (r:Tor))
    zero_le_one (hf.comp hc).continuousOn hd ((hg.comp hc).intervalIntegrable 0 1)
  have hh := fourierCoeff_eq_intervalIntegral g 0 0
  simp [coe_period] at hi
  simpa [fourierCoeff,hi] using hh

lemma lc_succ (H : ℕ) {y : ℝ} (hy : 0 ≤ y) (n : ℤ) :
    (n:ℂ) * lc (H+1) y n = ((H:ℂ)+1+y) * lc H y (n-1) + y * lc H y n := by
  let term := fun (m : ℕ) (j : ℤ) (x : Tor) => fourier (-j) x * layer m y x
  let a := (H:ℂ)+1+y
  let g := fun x => ω * ((a * term H (n-1) x + (y:ℂ) * term H n x) -
    (n:ℂ) * term (H+1) n x)
  have ht (m j) : Continuous (term m j) := (fourier _).continuous.mul (layer_cont m hy)
  have hg : Continuous g := by
    unfold g
    exact continuous_const.mul (((ht _ _).const_mul _ |>.add
      ((ht _ _).const_mul _)).sub ((ht _ _).const_mul _))
  have hd (t : ℝ) (h : t ∈ Set.Ioo (0:ℝ) 1) :
      HasDerivAt (fun r : ℝ => term (H+1) n (r:Tor)) (g t) t := by
    have hh := (character_deriv (-n) t).mul (layer_deriv H y h)
    convert! hh using 1
    unfold g term a
    rw [show -(n-1) = -n+1 by ring,fourier_add]
    push_cast
    unfold phase
    ring
  have he := periodic_deriv (ht (H+1) n) hg hd
  have hab : Continuous (fun x => a * term H (n-1) x + (y:ℂ) * term H n x) :=
    ((ht H (n-1)).const_mul a).add ((ht H n).const_mul (y:ℂ))
  unfold g at he
  rw [integral_const_mul,integral_sub
    (integrable_tor hab)
    (integrable_tor ((ht (H+1) n).const_mul (n:ℂ))),
    integral_add (integrable_tor ((ht H (n-1)).const_mul a)) (integrable_tor ((ht H n).const_mul (y:ℂ))),
    integral_const_mul,integral_const_mul,integral_const_mul] at he
  exact (sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left ω_ne)).symm

lemma layer_bound (H : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (x : Tor) :
    ‖layer H y x‖ ≤ 2^H*4 := by
  have hx : ‖phase x - 1‖ ≤ 2 := by
    simpa [one_add_one_eq_two] using norm_sub_le (phase x) 1
  have hd : 0 ≤ distSq (phase x) := sq_nonneg _
  have hd' : distSq (phase x) ≤ 4 := by
    rw [distSq,norm_sub_rev]
    nlinarith [norm_nonneg (phase x-1)]
  have hu : distSq (phase x)^y ≤ 4 := by
    apply (Real.rpow_le_rpow hd hd' hy).trans
    simpa using (Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 4 by norm_num) hy')
  rw [layer,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hd y)]
  exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) hu (Real.rpow_nonneg hd _) (by positivity)

lemma lc_bound (H : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (n : ℤ) :
    ‖lc H y n‖ ≤ 2^H*4 := by
  rw [lc,fourierCoeff]
  apply (norm_integral_le_of_norm_le (integrable_const ((2:ℝ)^H*4))
    (Eventually.of_forall fun x => ?_)).trans
  · simp
  rw [smul_eq_mul,norm_mul,norm_fourier,one_mul]
  exact layer_bound H hy hy' x

#print axioms lc_succ
end Trinomial.LogMultiplier
