import LogMultiplier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.Normed.Group.Tannery

/-! §9. Fourier coefficients on the circle and the regularized logarithm. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier

abbrev Tor := AddCircle (1:ℝ)
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

def phase (x : Tor) : ℂ := fourier 1 x

@[simp] lemma norm_fourier (n : ℤ) (x : Tor) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply,Circle.norm_coe]

@[simp] lemma norm_phase (x : Tor) : ‖phase x‖ = 1 := norm_fourier _ _

lemma phase_pow (x : Tor) (n : ℕ) : phase x ^ n = fourier n x := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ,ih,Nat.cast_succ,fourier_add];rfl

def K (j : ℤ) : ℝ := 1/(2*|(j:ℝ)|)

lemma absK (j : ℤ) : |K j| ≤ 1 := by
  by_cases hj : j = 0
  · simp [hj,K]
  have hh : 1 ≤ |(j:ℝ)| := by exact_mod_cast (show 1 ≤ |j| by rcases lt_or_gt_of_ne hj with h|h <;> simp [abs_of_neg,abs_of_pos,h] <;> omega)
  rw [K, abs_of_nonneg (by positivity)]
  exact (div_le_iff₀ (by linarith : 0 < 2*|(j:ℝ)|)).mpr (by linarith)

lemma K_nat (n : ℕ) : K n = 1/(2*n) := by simp [K]
lemma K_neg (n : ℤ) : K (-n) = K n := by simp [K]

def damp (r : ℝ) (j : ℤ) : ℂ := ((K j*r^j.natAbs:ℝ):ℂ)

lemma damp_bound {r : ℝ} (hr : 0 ≤ r) (j : ℤ) :
    ‖damp r j‖ ≤ r^j.natAbs := by
  simp only [damp,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_pow,abs_of_nonneg hr]
  exact mul_le_of_le_one_left (by positivity) (absK j)

lemma damp_series {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (x : Tor) :
    HasSum (fun j => damp r j * fourier j x) (symbol (r * phase x) : ℂ) := by
  have ha : ‖(r:ℂ)*phase x‖ < 1 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,norm_phase,mul_one];exact hr'
  let F := fun n : ℕ => ((r:ℂ)*phase x)^n / n
  let z := -Complex.log (1-(r:ℂ)*phase x)
  have hp : HasSum F z := Complex.hasSum_taylorSeries_neg_log ha
  have hu : HasSum (fun n : ℕ => conj (F (n+1))) (conj z) := by
    apply (hasSum_nat_add_iff 1 (f:=fun n => conj (F n))).mpr
    simpa [F,Function.comp_def] using hp.map (conj : ℂ →+* ℂ) Complex.continuous_conj
  have h := (hp.mul_left (1/2)).int_rec (hu.mul_left (1/2))
  have hz : 1/2*z+1/2*conj z = (symbol (r * phase x) : ℂ) := by
    have hh : z.re = symbol (r*phase x) := by simp [z,symbol,Complex.log_re]
    rw [←hh]
    apply Complex.ext <;> simp;ring
  rw [hz] at h
  refine h.congr_fun ?_
  intro j
  symm
  cases j with
  | ofNat n =>
    change 1/2*F n = damp r (n:ℤ) * fourier n x
    rw [damp,K_nat,Int.natAbs_natCast,← phase_pow]
    unfold F
    push_cast
    rw [mul_pow]
    simp only [div_eq_mul_inv,mul_inv]
    ring
  | negSucc n =>
    change 1/2*conj (F (n+1)) = damp r (-((n+1:ℕ):ℤ)) * fourier (-((n+1:ℕ):ℤ)) x
    rw [damp,K_neg,K_nat,Int.natAbs_neg,Int.natAbs_natCast,fourier_neg,← phase_pow]
    unfold F
    simp only [map_div₀,map_pow,map_mul,Complex.conj_ofReal,map_natCast]
    push_cast
    rw [mul_pow]
    simp only [div_eq_mul_inv,mul_inv]
    ring

def angular (l : ℝ) (H : ℕ) : C(Tor,ℂ) :=
  ⟨fun x => mult l H (phase x), (continuous_mult l H).comp (fourier 1).continuous⟩

def coeff (l : ℝ) (H : ℕ) := fourierCoeff (angular l H)

#print axioms damp_series
end Trinomial.LogMultiplier
