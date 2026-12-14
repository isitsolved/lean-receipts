import EnergyTrace
import FourierTrace

/-! §2, equation (A). A scaled Young inequality gives the same dependence
on the degree as Cauchy–Schwarz. All series are summed with HasSum. -/
noncomputable section
open Polynomial Real Trinomial.Residues Trinomial.FourierTrace
open scoped ComplexConjugate Classical
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]} {R : ℝ}

lemma young_series (Z : Finset ℂ) (v : ℂ → ℂ) {m b y : ℝ}
    (hm : 1 ≤ m) (hb : 0 < b) (hb' : b ≤ exp (-1/m))
    (hv : ∀ x ∈ Z, ‖v x‖ < 1)
    (he : logEnergy Z v ≤ m*(3+log (2*m)))
    (hy : HasSum (fun j : ℕ => (b^j)*(∑ x ∈ Z, v x^j).re / (j:ℝ)) y) :
    2*√m*y ≤ m*(3+2*log (2*m)) := by
  have hb0 : ‖(b:ℂ)‖ ≤ exp (-1/m) := by
    rwa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hb]
  have hb1 : ‖(b:ℂ)‖ < 1 := hb0.trans_lt (exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (by norm_num) (by linarith)))
  have hb2 := logEnergy_sum {0} (fun _ => (b:ℂ)) (by intro _ _;exact hb1)
  simp only [Finset.sum_singleton,logEnergy,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hb] at hb2
  have he' := logEnergy_sum Z v hv
  refine (hasSum_le ?_ (hy.mul_left (2*√m)) (he'.add (hb2.mul_left m))).trans ?_
  · intro j
    rw [← mul_div_assoc,← mul_div_assoc,← add_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    let z := ∑ x ∈ Z, v x^j
    have hl := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
    have h := mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 2*√m*b^j)
    have hq := sq_nonneg (‖z‖-√m*b^j)
    rw [sub_sq,mul_pow,sq_sqrt (by linarith)] at hq
    change 2*√m*(b^j*z.re) ≤ ‖z‖^2 + m*(b^j)^2
    linarith
  · have h := mul_le_mul_of_nonneg_left (diagonal_cost hm hb0) (by linarith : 0 ≤ m)
    linarith

lemma series_at_one (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hR : 1 < R) (he : R^N = (p:ℝ)^k) :
    HasSum (fun j : ℕ => exp (3/A.natDegree-log R)^j *
      (∑ x ∈ nodes A, shrink A.natDegree (fun z => (R:ℂ)*z⁻¹) x ^ j).re / j)
    (A.natDegree*log R) := by
  have h := first_log_identity hr ha
  have hp : 0 < R := by linarith
  rw [offset,hu,Nat.cast_one,log_one,radius_constant hr ha hu hp he,log_pow,zero_sub,neg_neg] at h
  refine h.congr_fun ?_
  intro j
  by_cases hj : j = 0
  · simp [hj]
  congr 1
  have hT : reciprocalTrace (cpoly A).roots (j:ℤ) = (inverseTrace (cpoly A).roots j).re := by
    rw [reciprocalTrace,if_neg (by exact_mod_cast hj),Int.natAbs_natCast]
    change _ = Complex.reAddGroupHom _
    rw [inverseTrace,map_multiset_sum,Multiset.map_map];rfl
  rw [hT,← inverse_nodes hr ha,← Complex.re_ofReal_mul,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [shrink,Complex.ofReal_pow,← mul_pow,← mul_assoc,← Complex.ofReal_mul,← exp_add]
  rw [show 3/(A.natDegree:ℝ)-log R + -3/A.natDegree = -log R by ring,
    exp_neg,exp_log hp,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (by exact_mod_cast hp.ne'),one_mul]

theorem radius_energy (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hu : (A.eval 1).natAbs = 1) (hR : 1 < R) (he : R^N = (p:ℝ)^k) :
    √(A.natDegree:ℝ)*log R ≤ 6+log (2*A.natDegree) := by
  have hm := degree_one_le ha
  have hm0 : 0 < (A.natDegree:ℝ) := by linarith
  by_cases h : 6 < A.natDegree * log R
  · have hb : exp (3/A.natDegree-log R) ≤ exp (-1/(A.natDegree:ℝ)) := by
      rw [exp_le_exp,sub_le_iff_le_add,← sub_le_iff_le_add',← sub_div,div_le_iff₀ hm0]
      linarith
    have hy := young_series _ _ hm (exp_pos _) hb
      (fun _ hx => shrink_lt hm (scaled_bound hr ha he hx))
      (energy_side hr ha he) (series_at_one hr ha hu hR he)
    apply le_of_mul_le_mul_left _ hm0
    linarith
  · have hl := log_nonneg (show 1 ≤ (2:ℝ)*A.natDegree by linarith)
    have hs : √(A.natDegree:ℝ) ≤ A.natDegree := by
      nlinarith [sq_sqrt hm0.le,sqrt_nonneg (A.natDegree:ℝ)]
    linarith [mul_le_mul_of_nonneg_right hs (log_nonneg hR.le)]

#print axioms radius_energy
end Trinomial.FiniteApplication
