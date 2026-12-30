import RGramShift

/-! Exact determinant of the shifted model moments. -/
namespace FiveHan
namespace Gram

lemma h_formula (n : ℕ) : h (n+1) = 2 * (-1 : ℤ)^(n+1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [h, c_next, ih, pow_succ (-1 : ℤ) (n+1), mul_assoc]

lemma sign_next (n : ℕ) : sign (n+1) = sign n * (-1 : ℤ)^n := by
  have hp : (n+1)*((n+1)-1)=n*(n-1)+2*n := by
    cases n with
    | zero => rfl
    | succ n => simp; ring
  unfold sign
  rw [hp, Nat.add_mul_div_left _ _ (by decide), pow_add]

theorem W_det (n : ℕ) (hn : 1 ≤ n) : (W n).det = (2 : ℤ)^(n-1) * sign n := by
  unfold W
  rw [Matrix.det_diagonal]
  cases n with
  | zero => omega
  | succ n =>
    induction n with
    | zero => simp [h, sign]
    | succ n ih =>
      rw [Fin.prod_univ_castSucc]
      have hv : (∏ i : Fin (n+1), h i.castSucc.val) = (2 : ℤ)^(n+1-1)*sign (n+1) :=
        ih (by omega)
      rw [hv, Fin.val_last, h_formula, sign_next (n+1)]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ (2 : ℤ) n]
      ring

end Gram

theorem model_det (n : ℕ) (hn : 1 ≤ n) :
    (hankel moment n).det = (2 : ℤ)^(n-1) * sign n * D n := by
  rw [Gram.factor, Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_mul,
    Gram.U_det, Gram.W_det n hn, Gram.J_det, one_mul, mul_one]

end FiveHan
