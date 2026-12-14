import FiniteScales

/-! §3, trace lemma. If the trace is zero and the reciprocal trace is
integral then the scaled factor has to agree with its signed reversal. -/
noncomputable section
open Polynomial Finset
namespace Trinomial.Scaled
set_option maxHeartbeats 800000

def sparse (R σ : ℝ) (N : ℕ) : ℝ[X] := C R*X^(N+1)-X^N-C σ

lemma coeff_mul_zero (P Q : ℝ[X]) : (P*Q).coeff 0 = P.coeff 0*Q.coeff 0 := by
  rw [coeff_zero_eq_eval_zero,eval_mul,coeff_zero_eq_eval_zero,coeff_zero_eq_eval_zero]

lemma first (P Q : ℝ[X]) :
    (P*Q).coeff 1 = P.coeff 0*Q.coeff 1 + P.coeff 1*Q.coeff 0 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i * Q.coeff j)]
  simp [sum_range_succ]

lemma square_sum (P : ℝ[X]) (n : ℕ) :
    (P*P.reflect n).coeff n = ∑ i ∈ range (n+1), (P.coeff i)^2 := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => P.coeff i*(P.reflect n).coeff j)]
  refine sum_congr rfl fun i hi => ?_
  rw [coeff_reflect,revAt_le (Nat.sub_le _ _),Nat.sub_sub_self (mem_range_succ_iff.mp hi),sq]

lemma sparse_coeff (R σ : ℝ) (N i : ℕ) :
    (sparse R σ N).coeff i =
      (if i=N+1 then R else 0) - (if i=N then 1 else 0) - (if i=0 then σ else 0) := by
  rw [sparse,coeff_sub,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow,coeff_C]

lemma matched {N : ℕ} (hn : 2 ≤ N) {R σ : ℝ} (G : ℝ[X])
    (hg0 : G.coeff 0 = -σ) (hgt : G.coeff (N+1) = R)
    (he : G*G.reflect (N+1) = sparse R σ N * (sparse R σ N).reflect (N+1)) :
    ∑ i ∈ (range (N+1)).erase 0, (G.coeff i)^2 = 1 := by
  let F := sparse R σ N
  let I := (range (N+1)).erase 0
  have hnI : N ∈ I := mem_erase.mpr ⟨by omega,mem_range.mpr (by omega)⟩
  have hf : ∑ i ∈ I, (F.coeff i)^2 = 1 := by
    rw [sum_eq_single_of_mem N hnI]
    · rw [show F = sparse R σ N from rfl,sparse_coeff]
      split_ifs <;> norm_num
      all_goals omega
    · intro i hi hne
      obtain ⟨h0,hu⟩ := mem_erase.mp hi
      have hl := mem_range.mp hu
      simp [F,sparse_coeff,h0,hne,hl.ne]
  have hsum := congrArg (fun P : ℝ[X] => P.coeff (N+1)) he
  change (G*G.reflect (N+1)).coeff (N+1) = (F*F.reflect (N+1)).coeff (N+1) at hsum
  rw [square_sum,square_sum,sum_range_succ,sum_range_succ _ (N+1),hgt] at hsum
  have hz : F.coeff 0 = -σ := by simp [F,sparse_coeff,show 0 ≠ N by omega]
  have ht : F.coeff (N+1) = R := by simp [F,sparse_coeff]
  have eq (P : ℝ[X]) := sum_erase_add (range (N+1)) (fun i => (P.coeff i)^2)
    (show 0 ∈ range (N+1) by simp)
  rw [← eq G,← eq F,hg0,hz,ht] at hsum
  unfold I at hf
  linarith

theorem rigidity {N : ℕ} (hn : 2 ≤ N) {R σ : ℝ} (hr : 1 < R) (hs : σ^2 = 1)
    (A B : ℝ[X]) (a b : ℕ) (ha : 0 < a) (_hb : 0 < b)
    (hA : A.natDegree = a) (hB : B.natDegree ≤ b) (hab : a+b=N+1)
    (hc : A.coeff 0 ^ 2 = 1) (hm : A.coeff a = 1)
    (hf : A*B = sparse R σ N) (ht : A.coeff (a-1) = 0)
    (T : ℤ) (hslope : A.coeff 1 = -R*T*A.coeff 0) :
    C (A.coeff 0) * A.reverse = A := by
  let c := A.coeff 0
  let G := C c * A.reflect a * B
  have hc' : c*c = 1 := by rw [← sq]; exact hc
  have hzero : (A*B).coeff 0 = -σ := by rw [hf];simp [sparse_coeff,show 0 ≠ N by omega]
  rw [coeff_mul_zero] at hzero
  have ht' : (A*B).coeff (N+1) = R := by simp [hf,sparse_coeff]
  rw [← hab,coeff_mul_add_eq_of_natDegree_le hA.le hB,hm,one_mul] at ht'
  have hg0 : G.coeff 0 = -σ := by
    unfold G
    rw [coeff_mul_zero,coeff_C_mul,
      coeff_reflect,revAt_zero,hm,mul_one];exact hzero
  have hdeg : (C c * A.reflect a).natDegree ≤ a :=
    (natDegree_C_mul_le ..).trans (by simpa [hA] using (natDegree_reflect_le (N:=a) (p:=A)))
  have hgT : G.coeff (N+1) = R := by
    unfold G
    rw [← hab,coeff_mul_add_eq_of_natDegree_le hdeg hB,coeff_C_mul,coeff_reflect,
      revAt_le le_rfl,Nat.sub_self,ht']
    change c*c*R = R
    rw [hc',one_mul]
  have he : G*G.reflect (N+1) = sparse R σ N * (sparse R σ N).reflect (N+1) := by
    unfold G
    rw [← hf,← hab,reflect_mul _ _ hdeg hB,reflect_mul _ _ hA.le hB,reflect_C_mul,reflect_reflect]
    have hc2 : C c * C c = (1:ℝ[X]) := by rw [← C_mul,hc',C_1]
    linear_combination (A.reflect a * B * A * B.reflect b)*hc2
  have hsq := matched hn G hg0 hgT he
  have h1 : (A*B).coeff 1 = 0 := by
    simp [hf,sparse_coeff,show 1 ≠ N by omega,show N ≠ 0 by omega]
  rw [first,hslope] at h1
  have hg1 : G.coeff 1 = -σ*R*T := by
    unfold G
    rw [first,coeff_C_mul,coeff_C_mul,coeff_reflect,coeff_reflect,revAt_zero,hm,
      revAt_le ha,ht]
    unfold c
    linear_combination h1 + R*T*hzero
  have hcost : (G.coeff 1)^2 ≤ 1 := by
    rw [← hsq]
    exact single_le_sum (f:=fun i => (G.coeff i)^2) (fun _ _ => sq_nonneg _)
      (mem_erase.mpr ⟨by decide,mem_range.mpr (by omega)⟩)
  have ht0 : T = 0 := by
    rw [hg1,mul_pow,mul_pow,neg_sq,hs,one_mul] at hcost
    by_contra hne
    have hz : (1:ℤ) ≤ T^2 := by have := sq_pos_of_ne_zero hne;omega
    have hz' : (1:ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast hz
    nlinarith [le_mul_of_one_le_right (sq_nonneg R) hz']
  have hag : (G.reflect (N+1)).coeff 1 = ((A*B).reflect (N+1)).coeff 1 := by
    unfold G
    rw [← hab,reflect_mul _ _ hdeg hB,reflect_mul _ _ hA.le hB,reflect_C_mul,reflect_reflect,
      first,first (A.reflect a),coeff_C_mul,coeff_C_mul,coeff_reflect a,coeff_reflect a,revAt_zero,hm,
      revAt_le ha,ht,hslope,ht0,Int.cast_zero]
    change c*c*_ + _ = _
    rw [hc'];ring
  rw [coeff_reflect,coeff_reflect,revAt_le (by omega),Nat.add_sub_cancel,hf] at hag
  have hgN : G.coeff N = -1 := by rw [hag];simp [sparse_coeff,show N ≠ 0 by omega]
  have hz := sum_erase_add ((range (N+1)).erase 0) (fun i => (G.coeff i)^2)
    (show N ∈ (range (N+1)).erase 0 by simp;omega)
  rw [hgN,hsq] at hz
  have hrest := (sum_eq_zero_iff_of_nonneg
    (s:=((range (N+1)).erase 0).erase N) (f:=fun i => (G.coeff i)^2)
    (fun _ _ => sq_nonneg _)).mp (by linarith)
  have hG : G = sparse R σ N := by
    ext i
    rw [sparse_coeff]
    by_cases h : i = N+1
    · subst i;simp [hgT]
    by_cases hi : i = N
    · subst i;simp [hgN,show N ≠ 0 by omega]
    by_cases h0 : i = 0
    · subst i;simp [hg0,show 0 ≠ N by omega]
    simp only [if_neg h,if_neg hi,if_neg h0,sub_zero]
    by_cases hi' : i < N+1
    · exact sq_eq_zero_iff.mp (hrest i (by simp [hi,h0,hi']))
    · apply coeff_eq_zero_of_natDegree_lt
      have hh : G.natDegree ≤ a+b := natDegree_mul_le.trans (Nat.add_le_add hdeg hB)
      omega
  have hne : B ≠ 0 := by intro h;rw [h,coeff_zero] at ht';linarith
  unfold reverse
  rw [hA]
  exact mul_right_cancel₀ hne (hG.trans hf.symm)

#print axioms matched
#print axioms rigidity
end Trinomial.Scaled
