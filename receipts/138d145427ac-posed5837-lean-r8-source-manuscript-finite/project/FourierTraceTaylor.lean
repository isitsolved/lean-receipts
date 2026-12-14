import FourierTraceEnergy

/-! §5. An explicit radius bound and Taylor remainder before solving for T_n. -/
noncomputable section
open Real Polynomial Trinomial.FiniteApplication
namespace Trinomial.FourierTrace
variable {p N k n : ℕ} {s : ℤ} {A : ℤ[X]} {β : ℂ}

lemma root_identity (hr : (p,s,N,k) ∈ remaining)
    (h : β^N * (β-1) = (s:ℂ)*(p:ℂ)^k) :
    ‖β‖^(N+1) * ‖1-β⁻¹‖ = (p:ℝ)^k := by
  have hp : 1 < ‖β‖ := (open_annulus hr h).1
  have hb : β ≠ 0 := norm_pos_iff.mp (by linarith)
  rw [← norm_eq hr.2.1 h,pow_succ,mul_assoc,← norm_mul,mul_sub,mul_one,mul_inv_cancel₀ hb]

theorem radial_log (hr : (p,s,N,k) ∈ remaining)
    (h : β^N * (β-1) = (s:ℂ)*(p:ℂ)^k) :
    |log ‖1-β⁻¹‖| ≤ log (2*(N+1)) := by
  have hp := (open_annulus hr h).1
  have htop : ‖1-β⁻¹‖ ≤ 2 := by
    have ht := norm_sub_le (1:ℂ) β⁻¹
    rw [norm_one,norm_inv] at ht
    linarith [inv_lt_one_of_one_lt₀ hp]
  have hn : 1 ≤ (N:ℝ)+1 := by linarith [Nat.cast_nonneg (α:=ℝ) N]
  have hlow : (2*((N:ℝ)+1))⁻¹ ≤ ‖1-β⁻¹‖ := by
    by_contra! hl
    rw [← one_div (2*((N:ℝ)+1)),lt_div_iff₀ (by positivity)] at hl
    have hbase : 1-‖1-β⁻¹‖ ≤ ‖β⁻¹‖ := by
      have := norm_sub_norm_le (1:ℂ) β⁻¹
      rw [norm_one] at this
      linarith
    have hb := one_add_mul_le_pow (by linarith : -2 ≤ ‖β⁻¹‖-1) (N+1)
    rw [add_sub_cancel,Nat.cast_add,Nat.cast_one] at hb
    have hpow : 1/2 < ‖β⁻¹‖^(N+1) := by
      nlinarith [mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (N:ℝ)+1)]
    have he := root_identity hr h
    have hβ : ‖β‖ ≠ 0 := by linarith
    have he' : ‖β⁻¹‖^(N+1) * (p:ℝ)^k = ‖1-β⁻¹‖ := by
      rw [← he,norm_inv,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ hβ)]
    have hq : (2:ℝ) < (p:ℝ)^k := by exact_mod_cast (height_bounds hr).1
    have he'' : 1 < ‖1-β⁻¹‖ := by nlinarith
    nlinarith
  refine abs_le.mpr ⟨?_,Real.log_le_log (by exact lt_of_lt_of_le (by positivity) hlow)
    (by linarith)⟩
  rw [← log_inv]
  exact log_le_log (by positivity) hlow

def step (N n : ℕ) : ℝ := 2*n/(N+1)
def mainExp (p N k n : ℕ) : ℝ := exp (step N n * log ((p:ℝ)^k))

private lemma radial_power (hr : (p,s,N,k) ∈ remaining)
    (h : β^N * (β-1) = (s:ℂ)*(p:ℂ)^k) (n : ℕ) :
    (β^n).re = mainExp p N k n * exp (-(step N n * log ‖1-β⁻¹‖)) * (β⁻¹^n).re := by
  have hp := (open_annulus hr h).1
  have hb : 0 < ‖β‖ := by linarith
  have hu : β⁻¹ ≠ 1 := by
    intro he
    have hn := congrArg norm he
    rw [norm_one,norm_inv] at hn
    exact (inv_lt_one_of_one_lt₀ hp).ne hn
  have h1 : ‖1-β⁻¹‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hu))
  have he : mainExp p N k n * exp (-(step N n * log ‖1-β⁻¹‖)) = (‖β‖^n)^2 := by
    rw [mainExp,← exp_add,← root_identity hr h,log_mul (pow_ne_zero _ hb.ne') h1,
      log_pow,Nat.cast_add,Nat.cast_one,step]
    rw [show 2*(n:ℝ)/(N+1) * ((N+1)*log ‖β‖ + log ‖1-β⁻¹‖) +
        -(2*(n:ℝ)/(N+1)*log ‖1-β⁻¹‖) = ((2:ℕ):ℝ)*(n*log ‖β‖) by
          push_cast; field_simp; ring]
    rw [exp_nat_mul,exp_nat_mul,exp_log hb]
  rw [he,inv_pow,Complex.inv_re,Complex.normSq_eq_norm_sq,norm_pow]
  field_simp

private lemma taylor_single (hr : (p,s,N,k) ∈ remaining)
    (h : β^N * (β-1) = (s:ℂ)*(p:ℂ)^k)
    (hw : step N n * log (2*(N+1)) ≤ 1) :
    |(β^n).re - mainExp p N k n * ((β⁻¹^n).re -
      step N n * (log ‖1-β⁻¹‖ * (β⁻¹^n).re))| ≤
      mainExp p N k n * (step N n * log (2*(N+1)))^2 := by
  let x := -(step N n * log ‖1-β⁻¹‖)
  have hs : 0 ≤ step N n := by unfold step; positivity
  have he : |x| ≤ step N n * log (2*(N+1)) := by
    rw [show x = _ from rfl,abs_neg,abs_mul,abs_of_nonneg hs]
    exact mul_le_mul_of_nonneg_left (radial_log hr h) hs
  have ht := abs_exp_sub_one_sub_id_le (he.trans hw)
  have ht' := ht.trans (show x^2 ≤ (step N n * log (2*(N+1)))^2 by
    nlinarith [sq_abs x,abs_nonneg x])
  have hb : |(β⁻¹^n).re| ≤ 1 := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_pow,norm_inv]
    exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (open_annulus hr h).1.le)
  have hm : 0 ≤ mainExp p N k n := (exp_pos _).le
  rw [radial_power hr h]
  calc
    _ = |mainExp p N k n * ((exp x - 1 - x)*(β⁻¹^n).re)| := by
      congr 1; unfold x; ring
    _ ≤ _ := by
      rw [abs_mul,abs_mul,abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _) hb).trans ht') hm

private lemma taylor_sum (hr : (p,s,N,k) ∈ remaining)
    (hw : step N n * log (2*(N+1)) ≤ 1) (Z : Multiset ℂ)
    (hz : ∀ β ∈ Z, β^N*(β-1) = (s:ℂ)*(p:ℂ)^k) :
    |(powerTrace Z n).re - mainExp p N k n * ((inverseTrace Z n).re - step N n * U Z n)| ≤
      Z.card * (mainExp p N k n * (step N n * log (2*(N+1)))^2) := by
  induction Z using Multiset.induction_on with
  | empty => simp [powerTrace,inverseTrace,U]
  | cons β Z ih =>
    have hb := taylor_single hr (hz β (Multiset.mem_cons_self _ _)) hw
    have ht := ih (fun _ h => hz _ (Multiset.mem_cons_of_mem h))
    have ha := (abs_add_le _ _).trans (add_le_add hb ht)
    simp only [powerTrace,inverseTrace,U,Multiset.map_cons,Multiset.sum_cons,
      Complex.add_re,Multiset.card_cons,Nat.cast_add,Nat.cast_one] at ha ⊢
    ring_nf at ha ⊢
    exact ha

/-- The Taylor step of §5, with a numerical error valid before division.
Subtracting T_n from the two traces gives the equivalent identity for D_n. -/
theorem taylor_trace (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hw : step N n * log (2*(N+1)) ≤ 1) :
    |(powerTrace (cpoly A).roots n).re - mainExp p N k n *
      ((inverseTrace (cpoly A).roots n).re - step N n * U (cpoly A).roots n)| ≤
      A.natDegree * (mainExp p N k n * (step N n * log (2*(N+1)))^2) := by
  rw [← roots_size A ha.monic]
  exact taylor_sum hr hw _ (fun _ hz => side_eq ha hz)

/-- Solve for T_n. Here c = (1-exp(-2nλ))/(2n/W), as in §5. -/
theorem taylor_solved (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hn : 0 < n) (hw : step N n * log (2*(N+1)) ≤ 1) :
    let v := mainExp p N k n
    let c := (1-v⁻¹) / step N n
    let Z := (cpoly A).roots
    let T := (inverseTrace Z n).re
    let D := (powerTrace Z n).re - T
    |T - D/(v-1) - U Z n / c| ≤
      A.natDegree * (v * (step N n * log (2*(N+1)))^2) / (v-1) := by
  have hx : 0 < step N n := by unfold step; positivity
  have hq : (2:ℝ) < (p:ℝ)^k := by exact_mod_cast (height_bounds hr).1
  have hv : 1 < mainExp p N k n := by
    apply Real.one_lt_exp_iff.mpr
    exact mul_pos hx (Real.log_pos (by linarith))
  have he (S T u a v : ℝ) (h1 : 1 < v) (h2 : 0 < a) :
      T - (S-T)/(v-1) - u/((1-v⁻¹)/a) = -(S-v*(T-a*u))/(v-1) := by
    have hp : 0 < v := by linarith
    have hd : 0 < v-1 := by linarith
    rw [show 1-v⁻¹ = (v-1)/v by field_simp]
    field_simp
    ring
  dsimp only
  rw [he _ _ _ _ _ hv hx,abs_div,abs_neg,abs_of_pos (sub_pos.mpr hv)]
  exact div_le_div_of_nonneg_right (taylor_trace hr ha hw) (sub_pos.mpr hv).le

#print axioms radial_log
#print axioms taylor_trace
#print axioms taylor_solved
end Trinomial.FourierTrace
