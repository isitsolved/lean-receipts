import B26.Operators

namespace B26.Fock
noncomputable section
open Finset
variable {ι : Type*} [LinearOrder ι] [Fintype ι]

lemma car (e : ι → ℝ) (x : State ι) :
    lower e (raise e x) + raise e (lower e x) = Balance.len e • x := by
  unfold raise lower
  simp only [lower_sum,raise_sum,smul_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  unfold Balance.len
  rw [sum_smul]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  rw [sum_eq_single i]
  · rw [← smul_add,← smul_add,car_index,if_pos rfl, pow_two, mul_smul]
  · intro j _ hj
    rw [smul_comm (e j) (e i),← smul_add,← smul_add,car_index,if_neg (Ne.symm hj),
      smul_zero,smul_zero]
  · simp

lemma nilpotent (e : ι → ℝ) (x : State ι) : raise e (raise e x) = 0 := by
  suffices h : raise e (raise e x) + raise e (raise e x) = 0 by
    funext s
    have hh := congrFun h s
    rw [Pi.add_apply,Pi.zero_apply,← two_mul] at hh
    exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
  unfold raise
  simp only [raise_sum,smul_sum]
  conv_lhs => rhs; rw [sum_comm]
  rw [← sum_add_distrib]
  refine sum_eq_zero fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_eq_zero fun j _ => ?_
  rw [smul_comm (e j) (e i),← smul_add,← smul_add,cre_index,smul_zero,smul_zero]

omit [Fintype ι] in
lemma ann_deg {p : ℕ} {x : State ι} (hx : Degree (p+1) x) (i : ι) :
    Degree p (ann i x) := by
  intro s hs
  by_cases h : i ∈ s
  · simp [ann,h]
  · rw [ann,if_neg h,hx _ (by rw [card_insert_of_notMem h]; omega),mul_zero]

omit [Fintype ι] in
lemma cre_deg {p : ℕ} {x : State ι} (hx : Degree p x) (i : ι) :
    Degree (p+1) (cre i x) := by
  intro s hs
  by_cases h : i ∈ s
  · rw [cre,if_pos h,hx _ (by
      have h' := card_pos.mpr ⟨i,h⟩
      rw [card_erase_of_mem h]; omega),mul_zero]
  · simp [cre,h]

lemma lower_deg {p : ℕ} {x : State ι} (hx : Degree (p+1) x) (e : ι → ℝ) :
    Degree p (lower e x) := by
  intro s hs
  rw [lower,Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply,ann_deg hx i s hs,smul_zero]

lemma raise_deg {p : ℕ} {x : State ι} (hx : Degree p x) (e : ι → ℝ) :
    Degree (p+1) (raise e x) := by
  intro s hs
  rw [raise,Finset.sum_apply]
  refine sum_eq_zero fun i _ => ?_
  rw [Pi.smul_apply,cre_deg hx i s hs,smul_zero]

lemma number {p : ℕ} {x : State ι} (hx : Degree p x) :
    ∑ i, cre i (ann i x) = (p:ℝ) • x := by
  funext s
  rw [Finset.sum_apply,Pi.smul_apply]
  simp only [occ,sum_ite_mem,univ_inter,sum_const]
  by_cases h : s.card = p
  · rw [h,Nat.cast_smul_eq_nsmul]
  · rw [hx s h,nsmul_zero,smul_zero]

lemma ann_trace {p : ℕ} {x : State ι} (hx : Degree p x) :
    ∑ i, sq (ann i x) = (p:ℝ) * sq x := by
  simpa only [ip_sum,adjoint,ip_smul,sq] using
    congrArg (fun t => ip t x) (number hx)

lemma cre_trace {q : ℕ} {x : State ι} (hx : Degree q x) :
    ∑ i, sq (cre i x) = ((Fintype.card ι:ℝ)-q) * sq x := by
  have he (i : ι) : sq (cre i x) = sq x - sq (ann i x) := by
    have hc := congrArg (fun s => ip s x) (car_index i i x)
    simp only [if_true,ip_add,adjoint] at hc
    rw [ip_comm (ann i (cre i x)),← adjoint] at hc
    unfold sq
    linarith
  simp_rw [he]
  rw [sum_sub_distrib,ann_trace hx,sum_const,card_univ,nsmul_eq_mul,sub_mul]

lemma lower_sq_le (e : ι → ℝ) (x : State ι) :
    sq (lower e x) ≤ Balance.len e * sq x := by
  have h := congrArg (fun t => ip t x) (car e x)
  simp only [ip_add,ip_smul,adj] at h
  rw [ip_comm (lower e (raise e x)),← adj] at h
  unfold sq
  have hp := sq_nn (raise e x)
  unfold sq at hp
  linarith

/-- A vector containing orbital e only sees the component of the
test vector containing that orbital. -/
lemma project_bound {e : ι → ℝ} {x : State ι} (h : raise e x = 0) (z : State ι) :
    Balance.len e * ip x z ^ 2 ≤ sq x * sq (lower e z) := by
  have h0 : lower e 0 = 0 := by
    funext t
    simp [lower,ann,Finset.sum_apply]
  have he := car e x
  rw [h,h0,zero_add] at he
  have hh : sq (lower e x) = Balance.len e * sq x := by
    unfold sq
    rw [← adj,he,ip_smul]
  have hm : ip (lower e x) (lower e z) = Balance.len e * ip x z := by
    rw [← adj,he,ip_smul]
  have hi := ip_sq (lower e x) (lower e z)
  rw [hm,hh] at hi
  rcases (show 0 ≤ Balance.len e from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with h'|h'
  · rw [← h', zero_mul]; exact mul_nonneg (sq_nn _) (sq_nn _)
  apply le_of_mul_le_mul_left _ h'
  linarith only [hi]

end
end B26.Fock
