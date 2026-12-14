import FourierTraceTaylor

/-! §5. Uniformly replace the individual radial multipliers in U_n by
powers of the common radius. Bernoulli's inequality bounds the logarithmic
tail and cancellation with min(j,n) controls the near part. -/
noncomputable section
open Real Polynomial Trinomial.FiniteApplication
namespace Trinomial.FourierTrace
variable {p N k n : ℕ} {s : ℤ} {A : ℤ[X]} {β : ℂ}

def rho (p N k : ℕ) := exp (-(log ((p:ℝ)^k) / (N+1)))
def radiusCost (N : ℕ) := log (2*(N+1:ℝ)) / (N+1:ℝ)
def loss (N n : ℕ) := ((n:ℝ)*radiusCost N) * log (3*(N+1:ℝ)) +
  (n+1:ℝ)*radiusCost N

lemma cost_nonneg (N : ℕ) : 0 ≤ radiusCost N := by
  have hl : 0 ≤ log (2*(N+1:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  unfold radiusCost
  positivity

lemma rho_interval (hr : (p,s,N,k) ∈ remaining) :
    0 < rho p N k ∧ rho p N k < 1 := by
  have hq : (2:ℝ) < (p:ℝ)^k := by exact_mod_cast (height_bounds hr).1
  exact ⟨exp_pos _,exp_lt_one_iff.mpr
    (neg_neg_of_pos (div_pos (log_pos (by linarith)) (by positivity)))⟩

lemma tail_log (hr : (p,s,N,k) ∈ remaining)
    (h : β^N*(β-1) = (s:ℂ)*(p:ℂ)^k) :
    -log (1-‖β⁻¹‖) ≤ log (3*(N+1:ℝ)) := by
  have hr1 : ‖β⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (open_annulus hr h).1
  have hb := one_add_mul_le_pow (by linarith [norm_nonneg β⁻¹] :
    -2 ≤ ‖β⁻¹‖ - 1) (N+1)
  rw [add_sub_cancel,Nat.cast_add,Nat.cast_one] at hb
  have he := root_identity hr h
  have hβ : ‖β‖ ≠ 0 := by linarith [(open_annulus hr h).1]
  have he' : ‖β⁻¹‖^(N+1) * (p:ℝ)^k = ‖1-β⁻¹‖ := by
    rw [← he,norm_inv,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hβ)]
  have ht := norm_sub_le (1:ℂ) β⁻¹
  rw [norm_one] at ht
  have hq : (3:ℝ) ≤ (p:ℝ)^k := by exact_mod_cast (height_bounds hr).1
  have hbound : (3*(N+1:ℝ))⁻¹ ≤ 1-‖β⁻¹‖ := by
    rw [← one_div,div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hq (pow_nonneg (norm_nonneg β⁻¹) (N+1))]
  have hl := log_le_log (by positivity) hbound
  rw [log_inv] at hl
  linarith

private lemma contract {x y : ℝ} (hx : x ≤ 0) (hy : y ≤ 0) :
    |exp x - exp y| ≤ |x-y| := by
  have aux {u v : ℝ} (hu : u ≤ 0) : exp u - exp v ≤ |u-v| := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (v-u)) (exp_pos u).le
    rw [← exp_add,add_sub_cancel] at h
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self (u-v)) (exp_pos u).le,
      mul_le_of_le_one_right (abs_nonneg (u-v)) (exp_le_one_iff.mpr hu)]
  exact abs_sub_le_iff.mpr ⟨aux hx,by rw [abs_sub_comm]; exact aux hy⟩

theorem common_radius (hr : (p,s,N,k) ∈ remaining)
    (h : β^N*(β-1) = (s:ℂ)*(p:ℂ)^k) (m : ℕ) :
    |‖β⁻¹‖^m - rho p N k ^ m| ≤ (m:ℝ) * radiusCost N := by
  have hp := (open_annulus hr h).1
  have hb : 0 < ‖β‖ := by linarith
  have h1 : ‖1-β⁻¹‖ ≠ 0 := by
    have he := root_identity hr h
    have hq : (2:ℝ) < (p:ℝ)^k := by exact_mod_cast (height_bounds hr).1
    intro hh
    rw [hh,mul_zero] at he
    linarith
  have ha : |log ‖β⁻¹‖ - log (rho p N k)| ≤ radiusCost N := by
    rw [rho,log_exp,←root_identity hr h,log_mul (pow_ne_zero _ hb.ne') h1,
      log_pow,Nat.cast_add,Nat.cast_one,norm_inv,log_inv]
    rw [show -log ‖β‖ - -(((N+1)*log ‖β‖ + log ‖1-β⁻¹‖)/(N+1)) =
        log ‖1-β⁻¹‖ / (N+1) by field_simp; ring,
      abs_div, abs_of_pos (by positivity : 0 < (N:ℝ)+1)]
    exact div_le_div_of_nonneg_right (radial_log hr h) (by positivity)
  have hz : 0 < ‖β⁻¹‖ := by rw [norm_inv]; positivity
  have hlt : ‖β⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hp
  obtain ⟨hu,hv⟩ := rho_interval hr
  have hd := contract (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
    (log_nonpos hz.le hlt.le)) (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg m)
    (log_nonpos hu.le hv.le))
  rw [exp_nat_mul,exp_log hz,exp_nat_mul,exp_log hu,← mul_sub,abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) m)] at hd
  exact hd.trans (mul_le_mul_of_nonneg_left ha (by positivity))

def uniformPair (r : ℝ) (z : ℂ) (j n : ℕ) :=
  (z^(j+n)).re + r^(2*min j n) * (z^((j-n)+(n-j))).re

def uniformSeries (r : ℝ) (Z : Multiset ℂ) (n j : ℕ) :=
  -(Z.map fun β => uniformPair r β⁻¹ j n).sum / (2*j:ℝ)

private def err (r : ℝ) (β : ℂ) (n j : ℕ) :=
  (pairTerm β⁻¹ j n - uniformPair r β⁻¹ j n)/(2*j:ℝ)

private def dom (N n : ℕ) (r : ℝ) (j : ℕ) : ℝ :=
  if j ≤ n then radiusCost N else
    (n * radiusCost N) * (r^(j-n) / ((j-n:ℕ):ℝ))

private lemma dom_sum {r : ℝ} (hr : 0 ≤ r) (hlt : r < 1) (N n : ℕ) :
    HasSum (dom N n r)
      (n * radiusCost N * (-log (1-r)) + (n+1:ℝ) * radiusCost N) := by
  have hh := (hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg hr] : |r| < 1)).mul_left
    (n * radiusCost N)
  have h0 : ∑ j ∈ Finset.range (n+1), dom N n r j = (n+1:ℝ)*radiusCost N := by
    trans ∑ _ ∈ Finset.range (n+1), radiusCost N
    · exact Finset.sum_congr rfl fun j hj =>
        if_pos (show j ≤ n from Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · simp [nsmul_eq_mul]
  rw [←h0,←hasSum_nat_add_iff]
  refine hh.congr_fun ?_
  intro j
  rw [dom,if_neg (by omega),show j+(n+1)-n = j+1 by omega,Nat.cast_add,Nat.cast_one]

private lemma err_bound (hr : (p,s,N,k) ∈ remaining)
    (h : β^N*(β-1) = (s:ℂ)*(p:ℂ)^k) (n j : ℕ) :
    ‖err (rho p N k) β n j‖ ≤ dom N n ‖β⁻¹‖ j := by
  have hc := cost_nonneg N
  have hl : ‖β⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (open_annulus hr h).1
  have hh := common_radius hr h (2*min j n)
  rw [Nat.cast_mul,Nat.cast_ofNat] at hh
  have hg := mul_le_mul hh (Complex.abs_re_le_norm (β⁻¹^((j-n)+(n-j)))) (abs_nonneg _)
    (by positivity)
  rw [norm_pow] at hg
  rw [err,pairTerm,uniformPair,add_sub_add_left_eq_sub,←sub_mul,Real.norm_eq_abs,
    abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)*j)]
  refine (div_le_div_of_nonneg_right hg (by positivity : 0 ≤ (2:ℝ)*j)).trans ?_
  by_cases h0 : j = 0
  · simpa [h0,dom] using hc
  have hj : 0 < (j:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
  rw [div_le_iff₀ (by positivity)]
  by_cases he : j ≤ n
  · rw [dom,if_pos he,min_eq_left he]
    refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hl.le)).trans ?_
    exact le_of_eq (by ring)
  · have ht : n < j := Nat.lt_of_not_ge he
    have hm : 0 < ((j-n:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht
    have hmn : ((j-n:ℕ):ℝ) ≤ j := by exact_mod_cast Nat.sub_le j n
    rw [dom,if_neg he,min_eq_right ht.le,Nat.sub_eq_zero_of_le ht.le,add_zero]
    field_simp
    exact mul_le_mul_of_nonneg_left hmn (by positivity)

private lemma err_one (hr : (p,s,N,k) ∈ remaining)
    (h : β^N*(β-1) = (s:ℂ)*(p:ℂ)^k) (n : ℕ) :
    ∃ e : ℝ, HasSum (err (rho p N k) β n) e ∧ |e| ≤ loss N n := by
  have hl : ‖β⁻¹‖ < 1 := by
    rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (open_annulus hr h).1
  have hd := dom_sum (norm_nonneg _) hl N n
  have he := (Summable.of_norm_bounded hd.summable (err_bound hr h n)).hasSum
  refine ⟨_,he,?_⟩
  rw [← Real.norm_eq_abs]
  refine (he.norm_le_of_bounded hd (err_bound hr h n)).trans ?_
  exact add_le_add (mul_le_mul_of_nonneg_left (tail_log hr h)
    (mul_nonneg (Nat.cast_nonneg _) (cost_nonneg N))) le_rfl

private lemma err_multiset (hr : (p,s,N,k) ∈ remaining) (n : ℕ)
    (Z : Multiset ℂ) (hz : ∀ β ∈ Z, β^N*(β-1) = (s:ℂ)*(p:ℂ)^k) :
    ∃ e : ℝ, HasSum (fun j => uniformSeries (rho p N k) Z n j - seriesTerm Z n j) e ∧
      |e| ≤ Z.card * loss N n := by
  induction Z using Multiset.induction_on with
  | empty => exact ⟨0,by simp [uniformSeries,seriesTerm],by simp⟩
  | cons β Z ih =>
    obtain ⟨e,he,eb⟩ := ih (fun _ h => hz _ (Multiset.mem_cons_of_mem h))
    obtain ⟨f,hf,fb⟩ := err_one hr (hz β (Multiset.mem_cons_self _ _)) n
    refine ⟨f+e,(hf.add he).congr_fun ?_,?_⟩
    · intro j
      simp only [uniformSeries,seriesTerm,Multiset.map_cons,Multiset.sum_cons,err]
      ring
    · rw [Multiset.card_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm (_ * _)]
      exact (abs_add_le _ _).trans (add_le_add fb eb)

/-- First replacement in §5. The bound is s log(2W)(n log(3W)+n+1)/W. -/
theorem freeze_radius (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (n : ℕ) :
    ∃ e : ℝ, HasSum (uniformSeries (rho p N k) (cpoly A).roots n)
      (U (cpoly A).roots n + e) ∧ |e| ≤ A.natDegree * loss N n := by
  obtain ⟨e,he,hb⟩ := err_multiset hr n (cpoly A).roots (fun _ h => side_eq ha h)
  rw [roots_size A ha.monic] at hb
  refine ⟨e,((U_expansion hr ha n).add he).congr_fun ?_,hb⟩
  intro j
  ring

#print axioms tail_log
#print axioms common_radius
#print axioms freeze_radius
end Trinomial.FourierTrace
