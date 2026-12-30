import HMatrixExact

/-! The small blocks arising between successive nonsingular Hankel sections. -/
namespace Han.Tail
open Matrix

/-- An upper anti-triangular matrix modulo two with odd anti-diagonal has odd determinant. -/
theorem anti {n : ℕ} (D : Matrix (Fin n) (Fin n) ℤ)
    (h₀ : ∀ i j : Fin n, i.val + j.val + 1 < n → 2 ∣ D i j)
    (h₁ : ∀ i j : Fin n, i.val + j.val + 1 = n → Exact 0 (D i j)) :
    Exact 0 D.det := by
  induction n with
  | zero => rw [det_fin_zero]; exact ⟨0,by simp⟩
  | succ n ih =>
    have hm : Exact 0 (D.submatrix Fin.succ (Fin.last n).succAbove).det := by
      rw [Fin.succAbove_last]
      apply ih
      · intro i j h
        apply h₀
        rw [Fin.val_succ,Fin.val_castSucc]
        omega
      · intro i j h
        apply h₁
        rw [Fin.val_succ,Fin.val_castSucc]
        omega
    have hp := h₁ 0 (Fin.last n) (by simp)
    rw [det_succ_row_zero, Fin.sum_univ_castSucc]
    have ho : Exact 0 ((-1 : ℤ) ^ (Fin.last n).val * D 0 (Fin.last n) *
        (D.submatrix Fin.succ (Fin.last n).succAbove).det) :=
      ((Exact.pow_odd (show Exact 0 (-1) from ⟨-1,by decide⟩) _).mul hp).mul hm
    apply ho.change
    rw [show (2 : ℤ)^(0+1) = 2 by decide, sub_add_eq_sub_sub, sub_right_comm, sub_self, zero_sub]
    apply dvd_neg.mpr
    apply Finset.dvd_sum
    intro i _
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (h₀ 0 i.castSucc
      (by simp only [Fin.val_zero,Fin.val_castSucc]; omega)) _) _

theorem two (D : Matrix (Fin 2) (Fin 2) ℤ) (hs : ∀ i j, D i j = D j i)
    (ha : Exact 2 (D 0 0)) (hb : Exact 1 (D 0 1)) (hf : 2 ∣ D 1 1) :
    Exact 2 D.det := by
  rw [det_fin_two, hs 1 0]
  obtain ⟨k,hk⟩ := ha
  obtain ⟨l,hl⟩ := hb
  obtain ⟨m,hm⟩ := hf
  rw [hk,hl,hm]
  exact ⟨2*k*m + m - 2*l^2 - 2*l - 1,by ring⟩

theorem three (D : Matrix (Fin 3) (Fin 3) ℤ) (hs : ∀ i j, D i j = D j i)
    (ha : Exact 2 (D 0 0)) (hb : 2 ∣ D 0 1) (hc : 2 ∣ D 0 2)
    (hd : 2 ∣ D 1 1) (he : Exact 0 (D 1 2)) (hf : 2 ∣ D 2 2) :
    Exact 2 D.det := by
  rw [det_fin_three, hs 1 0, hs 2 0, hs 2 1]
  obtain ⟨a,ha⟩ := ha
  obtain ⟨b,hb⟩ := hb
  obtain ⟨c,hc⟩ := hc
  obtain ⟨d,hd⟩ := hd
  obtain ⟨e,he⟩ := he
  obtain ⟨f,hf⟩ := hf
  rw [ha,hb,hc,hd,he,hf]
  exact ⟨2*(2*a+1)*d*f - a*(2*e+1)^2 - 2*e^2 - 2*e - 1 -
      b^2*f + b*c*(2*e+1) - c^2*d, by ring⟩

end Han.Tail
