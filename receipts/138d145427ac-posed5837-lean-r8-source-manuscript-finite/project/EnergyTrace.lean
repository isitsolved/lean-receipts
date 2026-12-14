import LogarithmicEnergy

/-! §2. The energy estimate and equation (1) for either actual side.
A degree-dependent logarithm is kept in place of log(2N). -/
noncomputable section
open Polynomial Real
open scoped Classical
namespace Trinomial.FiniteApplication
variable {p N k : ℕ} {s : ℤ} {A : ℤ[X]} {R : ℝ}

lemma degree_one_le (ha : Side p s N k A) : (1:ℝ) ≤ A.natDegree := by
  exact_mod_cast ha.pos

lemma scaled_bound (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hR : R^N = (p:ℝ)^k) {x : ℂ} (hx : x ∈ nodes A) :
    ‖shrink A.natDegree (fun z => (R:ℂ)*z⁻¹) x‖ ≤ exp (-1/(A.natDegree:ℝ)) := by
  have hm := degree_one_le ha
  have hn : 0 < (A.natDegree:ℝ) := by linarith
  have hx' := side_eq ha (Multiset.mem_toFinset.mp hx)
  have hR' : (R:ℂ)^N = (p:ℂ)^k := by exact_mod_cast hR
  have hnx := open_annulus hr hx'
  have h1 : ‖(R:ℂ)*x⁻¹‖^N ≤ 3 := by
    rw [← norm_pow,mul_pow,hR',norm_mul,norm_pow,Complex.norm_natCast,
      ← norm_eq hr.2.1 hx',inv_pow,norm_inv,norm_pow]
    have hpos : 0 < ‖x‖ := by linarith
    rw [mul_right_comm,mul_inv_cancel₀ (pow_ne_zero _ hpos.ne'),one_mul]
    have hb := norm_sub_le x 1
    rw [norm_one] at hb
    linarith
  have h2 : ‖(R:ℂ)*x⁻¹‖ ≤ exp (2/(A.natDegree:ℝ)) := by
    apply le_of_pow_le_pow_left₀ hr.2.2.1.ne' (exp_pos _).le
    rw [← exp_nat_mul]
    apply h1.trans
    apply le_trans (b:=(N:ℝ)*(2/A.natDegree)+1) _ (Real.add_one_le_exp _)
    rw [← mul_div_assoc]
    have hds : (A.natDegree:ℝ) ≤ N := by exact_mod_cast ha.small
    have hh : (2:ℝ) ≤ N*2/A.natDegree := (le_div_iff₀ hn).mpr (by linarith)
    linarith
  rw [shrink,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine (mul_le_mul_of_nonneg_left h2 (exp_pos _).le).trans_eq ?_
  rw [← exp_add];congr 1;ring

lemma energy_side (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hR : R^N = (p:ℝ)^k) :
    logEnergy (nodes A) (shrink A.natDegree (fun z => (R:ℂ)*z⁻¹)) ≤
      A.natDegree*(3+log (2*A.natDegree)) := by
  apply energy_upper _ _ (degree_one_le ha) (by rw [nodes_card hr ha])
    (fun _ hx => scaled_bound hr ha hR hx)
  exact separation_product hr ha (R:=(R:ℂ)) (by exact_mod_cast hR)

lemma inverse_nodes (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A) (j : ℕ) :
    (∑ x ∈ nodes A, (x⁻¹)^j) = inverseTrace (cpoly A).roots j := by
  rw [Finset.sum_eq_multiset_sum,nodes_val hr ha];rfl

lemma trace_scaled (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    (hR : R^N = (p:ℝ)^k) (j : ℕ) (hj : 0 < j) :
    ‖((exp (-3/A.natDegree) * R : ℝ):ℂ)^j * inverseTrace (cpoly A).roots j‖^2 ≤
    (j:ℝ)*(A.natDegree*(3+log (2*A.natDegree))) := by
  let v := shrink A.natDegree (fun z => (R:ℂ)*z⁻¹)
  have he := logEnergy_sum (nodes A) v (fun _ hx =>
    shrink_lt (degree_one_le ha) (scaled_bound hr ha hR hx))
  have h := (le_hasSum he j (by intros; positivity)).trans (energy_side hr ha hR)
  have heq : (∑ x ∈ nodes A, v x^j) =
      ((exp (-3/A.natDegree)*R : ℝ):ℂ)^j * inverseTrace (cpoly A).roots j := by
    rw [← inverse_nodes hr ha,Finset.mul_sum]
    apply Finset.sum_congr rfl;intro x _
    simp only [v,shrink,Complex.ofReal_mul,mul_pow,mul_assoc]
  rw [heq] at h
  rw [mul_comm (j:ℝ)]
  exact (div_le_iff₀ (by positivity : (0:ℝ) < ↑j)).mp h

theorem energy_trace (hr : (p,s,N,k) ∈ remaining) (ha : Side p s N k A)
    {j : ℕ} (hj : 0 < j) :
    ‖inverseTrace (cpoly A).roots j‖^2 ≤
    exp 6*j*A.natDegree*(3+log (2*A.natDegree)) := by
  let m : ℝ := A.natDegree
  have hm : 1 ≤ m := degree_one_le ha
  have hm0 : 0 < m := by linarith
  have hlog : 0 ≤ log (2*m) := Real.log_nonneg (by linarith)
  have he6 : 1 ≤ exp 6 := Real.one_le_exp_iff.mpr (by norm_num)
  by_cases h : j ≤ A.natDegree
  · obtain ⟨R,hpos,hR⟩ := scale_exists hr
    have h0 : 0 < R := by linarith
    have h1 := trace_scaled hr ha hR j hj
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity),
      mul_pow] at h1
    have hu : exp (-3) ≤ (exp (-3/m) * R)^j := by
      rw [mul_pow,← exp_nat_mul]
      refine le_trans (b:=exp (j*(-3/m))) ?_ (le_mul_of_one_le_right (exp_pos _).le
        (one_le_pow₀ hpos.le))
      rw [Real.exp_le_exp,← mul_div_assoc,le_div_iff₀ hm0]
      have : (j:ℝ) ≤ m := by unfold m; exact_mod_cast h
      linarith
    have hb := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hu 2)
      (sq_nonneg ‖inverseTrace (cpoly A).roots j‖)).trans h1
    rw [← exp_nat_mul,show (↑(2:ℕ):ℝ)*(-3) = -6 by norm_num,exp_neg,
      inv_mul_le_iff₀ (exp_pos _)] at hb
    exact hb.trans_eq (by ring)
  · have hj' : m ≤ (j:ℝ) := by unfold m; exact_mod_cast le_of_not_ge h
    have hb : ‖inverseTrace (cpoly A).roots j‖ ≤ m := by
      rw [← inverse_nodes hr ha]
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _x ∈ nodes A, (1:ℝ) := by
          apply Finset.sum_le_sum
          intro x hx
          rw [norm_pow,norm_inv]
          exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀
            (open_annulus hr (side_eq ha (Multiset.mem_toFinset.mp hx))).1.le)
        _ = m := by simp [nodes_card hr ha,m]
    have h3 : m ≤ exp 6*j := hj'.trans (le_mul_of_one_le_left (by positivity) he6)
    refine (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans ?_
    rw [sq]
    exact (mul_le_mul_of_nonneg_right h3 hm0.le).trans
      (le_mul_of_one_le_right (by positivity) (by change 1 ≤ 3+log (2*m);linarith))

#print axioms energy_side
#print axioms energy_trace
end Trinomial.FiniteApplication
