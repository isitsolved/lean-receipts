import FourierReplaceKernel

/-! §5. A cutoff estimate for the second radial replacement.
A logarithm is retained in the finite interval estimate. -/
noncomputable section
open Real Polynomial Trinomial.FiniteApplication Trinomial.Residues Finset
namespace Trinomial.FourierTrace
variable {p N k n : ℕ} {s : ℤ} {A : ℤ[X]} {β : ℂ}
private def H (m : ℕ) : ℝ := ∑ j ∈ range (m+1), 1/(j:ℝ)
private lemma harmonic (m : ℕ) (hm : 0 < m) : H m ≤ 1 + Real.log m := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [H,sum_range_succ]
  | succ m hm ih =>
    have h : 0 < (m:ℝ) := by exact_mod_cast hm
    have hp : 0 < (m:ℝ)+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos h hp)
    rw [Real.log_div h.ne' hp.ne'] at hl
    have he : (m:ℝ)/(m+1)-1 = -(1/(m+1)) := by field_simp; ring
    rw [he] at hl
    rw [H,sum_range_succ,Nat.cast_add,Nat.cast_one]
    unfold H at ih
    linarith

def lam (p N k : ℕ) := log ((p:ℝ)^k) / (N+1)
def envelope (p N k : ℕ) := exp (-(lam p N k)/3)

lemma lam_pos (hr : (p,s,N,k) ∈ remaining) : 0 < lam p N k := by
  have hq : (2:ℝ) < (p:ℝ)^k := by exact_mod_cast (height_bounds hr).1
  exact div_pos (log_pos (by linarith)) (by positivity)

lemma envelope_bound (hr : (p,s,N,k) ∈ remaining)
    (h : β^N*(β-1) = (s:ℂ)*(p:ℂ)^k) : ‖β⁻¹‖ ≤ envelope p N k := by
  have hl : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (open_annulus hr h).1
  have he := root_identity hr h
  have hβ : ‖β‖ ≠ 0 := by linarith [(open_annulus hr h).1]
  have he' : ‖β⁻¹‖^(N+1) * (p:ℝ)^k = ‖1-β⁻¹‖ := by
    rw [← he,norm_inv,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hβ)]
  have ht := norm_sub_le (1:ℂ) β⁻¹
  rw [norm_one] at ht
  have hq : (3:ℝ) ≤ (p:ℝ)^k := by exact_mod_cast (height_bounds hr).1
  have hp : 0 < (p:ℝ)^k := by linarith
  apply le_of_pow_le_pow_left₀ (show (N+1)*3 ≠ 0 by omega) (exp_pos _).le
  rw [←exp_nat_mul]
  rw [show (((N+1)*3:ℕ):ℝ) * (-(lam p N k)/3) = -log ((p:ℝ)^k) by
    unfold lam; push_cast; field_simp]
  rw [exp_neg,exp_log hp,pow_mul,←one_div ((p:ℝ)^k),le_div_iff₀ hp]
  apply le_of_mul_le_mul_right _ (by positivity : 0 < ((p:ℝ)^k)^2)
  have hc := pow_le_pow_left₀ (by positivity : 0 ≤ ‖β⁻¹‖^(N+1)*(p:ℝ)^k)
    (show ‖β⁻¹‖^(N+1)*(p:ℝ)^k ≤ 2 by linarith) 3
  rw [mul_pow] at hc
  nlinarith

lemma geometric_trace (hr : (p,s,N,k) ∈ remaining)
    (ha : Side p s N k A) (j : ℤ) :
    |reciprocalTrace (cpoly A).roots j| ≤
      A.natDegree * envelope p N k ^ j.natAbs := by
  have he : 0 < envelope p N k := exp_pos _
  rw [reciprocalTrace]
  split
  · rw [abs_zero]; positivity
  · rw [←roots_size A ha.monic]
    suffices ∀ Z : Multiset ℂ, (∀ β ∈ Z, ‖β⁻¹‖ ≤ envelope p N k) →
        |(Z.map fun β => (β⁻¹^j.natAbs).re).sum| ≤
          Z.card * envelope p N k ^ j.natAbs by
      exact this _ (fun _ hz => envelope_bound hr (side_eq ha hz))
    intro Z hz
    induction Z using Multiset.induction_on with
    | empty => simp
    | cons β Z ih =>
      rw [Multiset.map_cons,Multiset.sum_cons,Multiset.card_cons,Nat.cast_add,
        Nat.cast_one,add_mul,one_mul,add_comm (_ * _)]
      refine (abs_add_le _ _).trans (add_le_add ?_ (ih (fun _ h => hz _ (Multiset.mem_cons_of_mem h))))
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hz β (Multiset.mem_cons_self _ _)) _

lemma bias_basic (hr : (p,s,N,k) ∈ remaining) (Z : Multiset ℂ) (n j : ℕ) :
    ‖bias (rho p N k) Z n j‖ ≤
      n * lam p N k * |reciprocalTrace Z (- (j:ℤ)+n)| * (1/(j:ℝ)) := by
  have hl := lam_pos hr
  have he := (bias_coeff hr (min j n)).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast min_le_right j n :
      ((min j n:ℕ):ℝ) ≤ n) (by change 0 ≤ 2*lam p N k; positivity))
  rw [bias,Real.norm_eq_abs,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ 2*(j:ℝ))]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right he (abs_nonneg _))
    (by positivity : 0 ≤ 2*(j:ℝ))).trans ?_
  unfold lam
  rw [div_eq_mul_inv _ (2*(j:ℝ)),mul_inv,div_eq_mul_inv 1]
  exact le_of_eq (by ring)

lemma head_sum (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n)
    (J : ℕ) :
    |∑ j ∈ range (n+J+1), bias (rho p N k) (cpoly A).roots n j| ≤
      n * lam p N k * (scale A N * √((n+J:ℕ):ℝ)) * (1+log ((n+J:ℕ):ℝ)) := by
  have hl := lam_pos hr
  have hk : 0 ≤ scale A N := by unfold scale; positivity
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (harmonic (n+J) (by omega)) (by positivity))
  rw [H,mul_sum]
  apply sum_le_sum
  intro j hj
  rw [←Real.norm_eq_abs]
  refine (bias_basic hr _ n j).trans ?_
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity))
    (by positivity)
  have hle : (-(j:ℤ)+n).natAbs ≤ n+J := by
    have := mem_range.mp hj
    omega
  have h := T_energy ha (fun _ h => energy_trace hr ha h) (-(j:ℤ)+n).natAbs
  have he : reciprocalTrace (cpoly A).roots ((-(j:ℤ)+n).natAbs:ℤ) =
      reciprocalTrace (cpoly A).roots (-(j:ℤ)+n) := by
    simp only [reciprocalTrace,Int.natAbs_natCast,Int.natCast_eq_zero,Int.natAbs_eq_zero]
  rw [he] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by exact_mod_cast hle)) hk)

lemma tail_term (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (n J i : ℕ) :
    ‖bias (rho p N k) (cpoly A).roots n (i+(n+J+1))‖ ≤
      n * lam p N k * A.natDegree * envelope p N k ^ (J+1) * envelope p N k ^ i := by
  let j := i+(n+J+1)
  have hj : 1 ≤ (j:ℝ) := by exact_mod_cast (show 1 ≤ j by unfold j; omega)
  have hl := lam_pos hr
  have ht := geometric_trace hr ha (-(j:ℤ)+n)
  rw [show (-(j:ℤ)+n).natAbs = J+1+i by unfold j; omega,pow_add] at ht
  refine (bias_basic hr _ n j).trans ?_
  refine (mul_le_of_le_one_right
    (by positivity : 0 ≤ (n:ℝ)*lam p N k * |reciprocalTrace (cpoly A).roots (-(j:ℤ)+n)|)
    (one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1) hj |>.trans (by norm_num))).trans ?_
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ (n:ℝ)*lam p N k)).trans ?_
  exact le_of_eq (by ring)

def biasBound (p N k n J : ℕ) (A : ℤ[X]) :=
  n * lam p N k * (scale A N * √((n+J:ℕ):ℝ)) * (1+log ((n+J:ℕ):ℝ)) +
  n * lam p N k * A.natDegree * envelope p N k ^ (J+1) * (1-envelope p N k)⁻¹

lemma bias_bound (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n)
    (J : ℕ) {b : ℝ} (hb : HasSum (bias (rho p N k) (cpoly A).roots n) b) :
    |b| ≤ biasBound p N k n J A := by
  have hpos : 0 < envelope p N k := exp_pos _
  have hlt : envelope p N k < 1 := exp_lt_one_iff.mpr
    (div_neg_of_neg_of_pos (neg_lt_zero.mpr (lam_pos hr)) (by norm_num))
  have hg := (hasSum_geometric_of_lt_one hpos.le hlt).mul_left
    (n * lam p N k * A.natDegree * envelope p N k ^ (J+1))
  let f := bias (rho p N k) (cpoly A).roots n
  let C := ∑ j ∈ range (n+J+1), f j
  have hh : HasSum (fun i => f (i+(n+J+1))) (b-C) := by
    rw [hasSum_nat_add_iff,sub_add_cancel]
    exact hb
  have ht := hh.norm_le_of_bounded hg (tail_term hr ha n J)
  rw [Real.norm_eq_abs] at ht
  exact (abs_add_le C (b-C) |>.trans (add_le_add (head_sum hr ha hn J) ht)) |>
    (fun h => by rw [add_sub_cancel] at h; exact h)

/-- Quantitative estimate after both multiplier replacements, at any cutoff J. -/
theorem U_replacement (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (hn : 0 < n)
    (J : ℕ) :
    let Z := (cpoly A).roots
    |U Z n + convolution (reciprocalTrace Z) n + diagonal (rho p N k) Z n| ≤
      biasBound p N k n J A + A.natDegree * loss N n := by
  obtain ⟨e,he,hs⟩ := bias_series hr ha hn
  have hb := bias_bound hr ha hn J hs
  have h := (abs_sub _ _).trans (add_le_add hb he)
  dsimp only
  convert! h using 2
  ring

#print axioms U_replacement
end Trinomial.FourierTrace
