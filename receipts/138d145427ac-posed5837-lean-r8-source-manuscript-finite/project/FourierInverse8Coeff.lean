import FourierInverse8Abel

/-! §9. Fourier coefficient identity for the polynomial multiplier. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def h (l : ℝ) (H : ℕ) (j : ℤ) := (coeff l H j).re
def pcoeff (l : ℝ) (H : ℕ) (j : ℤ) :=
  (fourierCoeff (fun x => poly l H (phase x)) j).re

lemma integrable_tor {f : Tor → ℂ} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma fc_add {f g : Tor → ℂ} (hf : Continuous f) (hg : Continuous g) (n : ℤ) :
    fourierCoeff (fun x => f x + g x) n = fourierCoeff f n + fourierCoeff g n := by
  exact congrFun (fourierCoeff.add (integrable_tor hf) (integrable_tor hg)) n

lemma poly_cont (l : ℝ) (H : ℕ) : Continuous (fun x : Tor => poly l H (phase x)) := by
  unfold poly phase
  fun_prop

lemma kernel_identity (l : ℝ) {H : ℕ} (hH : 0 < H) (hs : Summable (coeff l H)) (n : ℤ) :
    ∑' j, h l H j * K (n-j) = l * h l H n + (1+|l|)*pcoeff l H n := by
  have hx : Summable (fun j => coeff l H j * (K (n-j):ℂ)) := by
    apply Summable.of_norm_bounded hs.norm
    intro j
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_right (norm_nonneg _) (absK _)
  have he : (fun x => angular l H x * (symbol (phase x):ℂ)) =
      (fun x => (l:ℂ) * angular l H x + ((1+|l|:ℝ):ℂ) * poly l H (phase x)) := by
    funext x
    push_cast
    change mult l H (phase x) * _ = _ * mult l H (phase x) + _
    linear_combination multiply l hH (phase x) (norm_phase x)
  have eq := coeff_symbol l hH hs n
  rw [he,fc_add ((angular l H).continuous.const_mul _) ((poly_cont l H).const_mul _),
    fourierCoeff.const_mul,fourierCoeff.const_mul] at eq
  have e := congrArg Complex.re eq
  rw [Complex.re_tsum hx] at e
  simpa only [Complex.add_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,
    sub_zero,h,coeff,pcoeff] using e

lemma pcoeff_succ (l : ℝ) (H : ℕ) (n : ℤ) :
    pcoeff l (H+1) n = pcoeff l H (n-1) - pcoeff l H n := by
  let P := fun x : Tor => poly l H (phase x)
  have he : (fun x => poly l (H+1) (phase x)) =
      (fun x => phase x * P x + (-1:ℂ) * P x) := by
    funext x;unfold P poly;rw [pow_succ];ring
  have hh : fourierCoeff (fun x => phase x * P x) n = fourierCoeff P (n-1) := by
    simp only [fourierCoeff,smul_eq_mul,show -(n-1) = -n+1 by ring,fourier_add,phase,mul_assoc]
  have hc : Continuous P := poly_cont l H
  unfold pcoeff
  have hf : Continuous (fun x => phase x * P x) := (fourier 1).continuous.mul hc
  rw [he,fc_add hf (hc.const_mul _),hh,fourierCoeff.const_mul]
  simp [P,sub_eq_add_neg]

lemma pcoeff_zero (l : ℝ) (n : ℤ) :
    pcoeff l 0 n =
      (if n=2 then (1+rad l)⁻¹ else 0) +
      (if n=1 then -(2-rad l)/(1+rad l) else 0) +
      (if n=0 then (1+rad l)⁻¹ else 0) := by
  let a := (1+rad l)⁻¹
  let b := -(2-rad l)/(1+rad l)
  have he : (fun x => poly l 0 (phase x)) = (fun x : Tor =>
      ((a:ℂ) * fourier 2 x + (b:ℂ) * fourier 1 x) + (a:ℂ) * fourier 0 x) := by
    funext x
    have hp : phase x ^ 2 = fourier 2 x := by simpa using phase_pow x 2
    rw [←hp,poly,pow_zero,one_mul]
    have hz : fourier 0 x = 1 := by simp
    rw [hz]
    unfold a b phase
    push_cast
    ring
  have ha : Continuous (fun x : Tor => (a:ℂ) * fourier 2 x) := by fun_prop
  have hb : Continuous (fun x : Tor => (b:ℂ) * fourier 1 x) := by fun_prop
  have hc : Continuous (fun x : Tor => (a:ℂ) * fourier 0 x) := by fun_prop
  have hab : Continuous (fun x : Tor => (a:ℂ)*fourier 2 x + (b:ℂ)*fourier 1 x) := ha.add hb
  rw [pcoeff,he,fc_add hab hc,fc_add ha hb]
  simp only [fourierCoeff.const_mul,fourierCoeff_fourier,Pi.single_apply]
  split_ifs <;> simp only [mul_zero,mul_one,Complex.add_re,Complex.ofReal_re,Complex.zero_re] <;> rfl

#print axioms kernel_identity
end Trinomial.LogMultiplier
