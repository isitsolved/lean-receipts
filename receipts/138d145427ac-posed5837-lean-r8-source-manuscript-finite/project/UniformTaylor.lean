import FourierData

/-! §5. Uniform bound for the two errors in T_approx, after the bias bound.
The constants are kept explicit. The first term loses only one power of
step after division, and the second term is divided by at least L/4. -/
noncomputable section
open Polynomial Real Trinomial.FiniteApplication Trinomial.FourierTrace Trinomial.FinalWindow
namespace Trinomial.Uniform
variable {p N k n : ℕ} {A : ℤ[X]} {M E L U : ℝ}

lemma exp_upper (d : Base p N k n A M E L U) : mainExp p N k n ≤ 2 := by
  have ht := d.half.trans (log_half (x:=2) le_rfl)
  exact (exp_le_exp.mpr ht).trans_eq (exp_log (by norm_num))

lemma exp_lower (p N k n : ℕ) :
    step N n * log ((p:ℝ)^k) ≤ mainExp p N k n - 1 :=
  le_sub_iff_add_le.mpr (add_one_le_exp _)

private lemma pos_step (hn : 1 ≤ n) (N : ℕ) : 0 < step N n := by
  unfold step
  have : 0 < n := hn
  positivity

private lemma pos_L (d : Base p N k n A M E L U) : 0 < L := by
  exact lt_of_lt_of_le zero_lt_one d.oneL

lemma denom_lower_log (d : Base p N k n A M E L U) :
    log ((p:ℝ)^k)/2 ≤ denom p N k n := by
  have ht := pos_step d.nlo N
  have hL := pos_L d
  have hx : 0 < log ((p:ℝ)^k) := lt_of_lt_of_le (by positivity) d.blo
  have he : 0 < mainExp p N k n := exp_pos _
  rw [denom,le_div_iff₀ ht,
    show 1-(mainExp p N k n)⁻¹ = (mainExp p N k n-1)/mainExp p N k n by field_simp,
    le_div_iff₀ he]
  calc
    _ ≤ log ((p:ℝ)^k)/2 * step N n * 2 :=
      mul_le_mul_of_nonneg_left (exp_upper d) (by positivity)
    _ = step N n * log ((p:ℝ)^k) := by ring
    _ ≤ _ := exp_lower p N k n

lemma denom_lower (d : Base p N k n A M E L U) : L/4 ≤ denom p N k n :=
  le_trans (by linarith [d.blo]) (denom_lower_log d)

lemma log_cost (d : Base p N k n A M E L U) :
    log (2*(N+1:ℝ)) ≤ 2*M ∧ log (3*(N+1:ℝ)) ≤ 2*M := by
  obtain ⟨s,hr,_⟩ := d.tuple
  have hn : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N from hr.2.2.1)
  have h3 : log (3*(N+1:ℝ)) ≤ 2*M := calc
    _ ≤ log (3*(2*N:ℝ)) := log_le_log (by positivity) (by linarith)
    _ = log 3 + M := by rw [log_mul (by norm_num) (by positivity),d.mass]
    _ ≤ _ := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),d.big]
  exact ⟨(log_le_log (by positivity) (by linarith)).trans h3,h3⟩

lemma degree_step (d : Base p N k n A M E L U) :
    (A.natDegree:ℝ) * step N n ≤ 2*M^2 := by
  obtain ⟨_,_,ha⟩ := d.tuple
  have hdeg : (A.natDegree:ℝ) ≤ N := by exact_mod_cast ha.small
  rw [step,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (2*M^2)]
  exact mul_le_mul (by linarith) (by linarith [d.nhi]) (by positivity) (by positivity)

lemma degree_cost (d : Base p N k n A M E L U) :
    (A.natDegree:ℝ) * radiusCost N ≤ 2*M := by
  obtain ⟨_,_,ha⟩ := d.tuple
  have hdeg : (A.natDegree:ℝ) ≤ N := by exact_mod_cast ha.small
  have hlog : 0 ≤ log (2*(N+1:ℝ)) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  rw [radiusCost,← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm (2*M)]
  exact mul_le_mul (by linarith) (log_cost d).1 hlog (by positivity)

lemma degree_loss (d : Base p N k n A M E L U) :
    (A.natDegree:ℝ) * loss N n ≤ 8*M^4 := by
  have hM : 1 ≤ M := by linarith [d.big]
  have hm : 0 < M := by linarith
  have hg : 0 ≤ log (3*(N+1:ℝ)) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have h1 : 0 ≤ (A.natDegree:ℝ) * radiusCost N :=
    mul_nonneg (Nat.cast_nonneg _) (cost_nonneg _)
  have hn : (n:ℝ)+1 ≤ 2*M^2 := by linarith [d.nhi,one_le_pow₀ (n:=2) hM]
  calc
    _ = ((n:ℝ)*log (3*(N+1:ℝ)) + (n+1:ℝ))*(A.natDegree*radiusCost N) := by
      unfold loss
      ring
    _ ≤ (M^2*(2*M) + 2*M^2)*(2*M) := by
      exact mul_le_mul (add_le_add (mul_le_mul d.nhi (log_cost d).2 hg (by positivity)) hn)
        (degree_cost d) h1 (by positivity)
    _ ≤ _ := by linarith [pow_le_pow_right₀ hM (show 3 ≤ 4 by decide)]

/-- Taylor part of the total error, after division by exp(x) - 1. -/
lemma taylor_part (d : Base p N k n A M E L U) :
    A.natDegree * (mainExp p N k n * (step N n * log (2*(N+1)))^2) /
      (mainExp p N k n-1) ≤ 32*M^4/L := by
  obtain ⟨_,hr,_⟩ := d.tuple
  have hv := main_gt hr d.nlo
  have hL := pos_L d
  have ht := pos_step d.nlo N
  have hlog : 0 ≤ log (2*(N+1:ℝ)) :=
    log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N])
  have hmin : step N n * (L/2) ≤ mainExp p N k n - 1 :=
    (mul_le_mul_of_nonneg_left d.blo ht.le).trans (exp_lower _ _ _ _)
  rw [div_le_iff₀ (sub_pos.mpr hv)]
  calc
    _ = (A.natDegree * step N n) * mainExp p N k n *
        (log (2*(N+1:ℝ)))^2 * step N n := by ring
    _ ≤ (2*M^2)*2*(2*M)^2*step N n :=
      mul_le_mul_of_nonneg_right (mul_le_mul
        (mul_le_mul (degree_step d) (exp_upper d) (by linarith) (by positivity))
        (pow_le_pow_left₀ hlog (log_cost d).1 2) (sq_nonneg _) (by positivity)) ht.le
    _ = 32*M^4/L * (step N n * (L/2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hmin (by positivity)

/-- Both errors have denominator L. The numerator bound uses only M≥9 and U≥1. -/
lemma collect_error {M L U : ℝ} (hM : 9 ≤ M) (hU : 1 ≤ U) (hL : U^4 = L) :
    32*M^4/L + (M^12*U^2 + 8*M^4)/(L/4) ≤ M^14/U^2 := by
  have hm : 1 ≤ M := by linarith
  have hu : 0 < U := by linarith
  have hm' : M^4 ≤ M^12*U^2 :=
    (pow_le_pow_right₀ hm (by decide : 4 ≤ 12)).trans
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU))
  have hlarge : 68 * (M^12*U^2) ≤ M^2*(M^12*U^2) :=
    mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
  calc
    _ = (64*M^4 + 4*(M^12*U^2))/L := by rw [← hL]; field_simp; ring
    _ ≤ (M^2*(M^12*U^2))/L := by
      exact div_le_div_of_nonneg_right (by linarith) (by rw [← hL]; positivity)
    _ = _ := by rw [← hL]; field_simp

theorem total_small (d : Base p N k n A M E L U) {J : ℕ}
    (hb : biasBound p N k n J A ≤ M^12*U^2) :
    totalError p N k n J A ≤ M^14/U^2 := by
  have hL := pos_L d
  have hd := denom_lower d
  have hd0 : 0 < L/4 := by positivity
  have hu : 1 ≤ U := d.oneU
  unfold totalError
  apply le_trans _ (collect_error (by linarith [d.big]) hu d.fourth)
  apply add_le_add (taylor_part d)
  exact (div_le_div_of_nonneg_right (add_le_add hb (degree_loss d))
    (hd0.le.trans hd)).trans (div_le_div_of_nonneg_left (by positivity) hd0 hd)

#print axioms denom_lower
#print axioms taylor_part
#print axioms total_small
end Trinomial.Uniform
