import RCore

/-! The leading blocks of the Jacobi matrix satisfy the continuant recurrence. -/
namespace FiveHan.Gram

def entry (i j : ℕ) : ℤ :=
  (if j + 1 = i then 1 else 0) + (if j = i then a i else 0) +
  (if j = i + 1 then c i else 0)

def J (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := fun i j => entry i.val j.val

lemma entry_diag (i : ℕ) : entry i i = a i := by
  simp [entry]

lemma entry_up (i : ℕ) : entry i (i+1) = c i := by
  simp [entry, show i+1+1 ≠ i by omega]

lemma entry_down (i : ℕ) : entry (i+1) i = 1 := by
  simp [entry, show i ≠ i+1+1 by omega]

lemma entry_far {i j : ℕ} (h : i+1 < j ∨ j+1 < i) : entry i j = 0 := by
  simp only [entry, if_neg (show j+1 ≠ i by omega), if_neg (show j ≠ i by omega),
    if_neg (show j ≠ i+1 by omega), add_zero]

private theorem even_pow (i : ℕ) : (-1 : ℤ) ^ (i+i) = 1 := by
  rw [← two_mul, pow_mul, show (-1 : ℤ)^2 = 1 by decide, one_pow]

private theorem minor_det (n : ℕ) :
    ((J (n+2)).submatrix Fin.castSucc (Fin.last n).castSucc.succAbove).det =
      c n * (J n).det := by
  rw [Matrix.det_succ_column _ (Fin.last n),
    Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · rw [Fin.val_last, even_pow, one_mul, Matrix.submatrix_apply,
      Fin.succAbove_castSucc_self, Fin.succAbove_last]
    have h :
        ((J (n+2)).submatrix Fin.castSucc (Fin.last n).castSucc.succAbove).submatrix
          Fin.castSucc Fin.castSucc = J n := by
      ext i j
      rw [Matrix.submatrix_apply, Matrix.submatrix_apply,
        Fin.succAbove_castSucc_of_lt _ _ (Fin.castSucc_lt_last j)]
      rfl
    rw [h]
    exact congrArg (fun z : ℤ => z * (J n).det) (entry_up n)
  · intro i _ hi
    have lt : i.val < n := by
      by_contra! h
      exact hi (Fin.ext (by simp; omega))
    rw [Matrix.submatrix_apply, Fin.succAbove_castSucc_self]
    have hz : J (n+2) i.castSucc (Fin.last n).succ = 0 :=
      entry_far (i := i.val) (j := n+1) (by omega)
    rw [hz, mul_zero, zero_mul]

theorem J_step (n : ℕ) :
    (J (n+2)).det = a (n+1) * (J (n+1)).det - c n * (J n).det := by
  rw [Matrix.det_succ_row _ (Fin.last (n+1)), Fin.sum_univ_castSucc,
    Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · have hpow : (-1 : ℤ)^((n+1)+n) = -1 := by
      rw [show n+1+n=n+n+1 by omega, pow_succ, even_pow, one_mul]
    have hsub : (J (n+2)).submatrix Fin.castSucc Fin.castSucc = J (n+1) := rfl
    have hdiag : J (n+2) (Fin.last (n+1)) (Fin.last (n+1)) = a (n+1) :=
      entry_diag _
    have hdown : J (n+2) (Fin.last (n+1)) (Fin.last n).castSucc = 1 :=
      entry_down _
    rw [Fin.succAbove_last, hdiag, hdown, hsub, minor_det, Fin.val_last,
      Fin.val_castSucc, Fin.val_last, even_pow, hpow]
    ring
  · intro i _ hi
    have lt : i.val < n := by
      by_contra! h
      exact hi (Fin.ext (by simp; omega))
    have hz : J (n+2) (Fin.last (n+1)) i.castSucc = 0 :=
      entry_far (i := n+1) (j := i.val) (by omega)
    rw [hz, mul_zero, zero_mul]

theorem J_det (n : ℕ) : (J n).det = D n := by
  induction n using Nat.twoStepInduction with
  | zero => exact Matrix.det_fin_zero
  | one =>
    rw [Matrix.det_fin_one]
    exact entry_diag 0
  | more n h0 h1 => rw [J_step, h0, h1, D]

end FiveHan.Gram
