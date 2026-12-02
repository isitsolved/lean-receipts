import MenageBasic

namespace Menage

/-- Terms of the positive expansion, padded to a common summation range. -/
def summand (n d m j : ℕ) :=
  if 2*j ≤ d then d.choose j * U (n - (2*j)*m) else 0

def expansion (d m : ℕ) := ∑ j ∈ Finset.range (d*m+1), summand (d*m) d m j

private theorem residual_factor {n d m t : ℕ} (h : n=d*m) (_ht : t ≤ d) :
    n-t*m = (d-t)*m := by rw [h, Nat.sub_mul]

private theorem factors_of_two {x y : ℕ} (hy : 2 ≤ y) (h : x*y=2) : x=1 ∧ y=2 := by
  have hx : 0 < x := by by_contra! he; simp [Nat.eq_zero_of_le_zero he] at h
  have hy' : y ≤ 2 := h ▸ Nat.le_mul_of_pos_left _ hx
  have hy2 : y=2 := by omega
  rw [hy2] at h
  exact ⟨by omega, hy2⟩

private theorem summand_le {n d m e l j : ℕ} (hd : 0 < d) (hl : 2 ≤ l)
    (hn : n=d*m) (hn' : n=e*l) (hde : d < e) (hex : n ≠ 6 ∨ e ≠ 3) :
    summand n d m j ≤ summand n e l j := by
  by_cases hj : 2*j ≤ d
  · rw [summand, summand, if_pos hj, if_pos (by omega)]
    have hml : l < m := by
      by_contra! h
      have h1 := Nat.mul_le_mul_left d h
      have h2 := Nat.mul_lt_mul_of_pos_right hde (by omega : 0 < l)
      omega
    have harg : n-(2*j)*m ≤ n-(2*j)*l := Nat.sub_le_sub_left
      (Nat.mul_le_mul_left _ hml.le) _
    refine Nat.mul_le_mul (Nat.choose_le_choose _ hde.le) ?_
    by_cases ha : 2 ≤ n-(2*j)*m
    · exact U_mono ha harg
    · have haf := residual_factor hn hj
      have h0 : d=2*j := by
        by_contra hdj
        have h1 : 0 < d-2*j := by omega
        have h2 := Nat.le_mul_of_pos_left m h1
        omega
      have ha0 : n-(2*j)*m=0 := by simp [haf, h0]
      rw [ha0, U_zero]
      have hb := residual_factor hn' (show 2*j ≤ e by omega)
      have hbpos : 0 < (e-2*j)*l := Nat.mul_pos (by omega) (by omega)
      have hbge := Nat.le_mul_of_pos_left l (show 0 < e-2*j by omega)
      by_cases h3 : 3 ≤ n-(2*j)*l
      · exact U_pos h3
      · have hh := factors_of_two hl (show (e-2*j)*l=2 by omega)
        have heq : e=d+1 := by omega
        have he2 : n=2*(d+1) := by rw [hn', heq, hh.2]; ring
        have h3m : 3 ≤ m := by omega
        have hbound := Nat.mul_le_mul_left d h3m
        have d2 : d=2 := by omega
        exact (hex.elim (fun h => h (by omega)) (fun h => h (by omega))).elim
  · simp [summand, hj]

private theorem positive_first {n e l : ℕ} (he : 2 ≤ e) (hl : 2 ≤ l)
    (hn : n=e*l) (hex : n ≠ 6 ∨ e ≠ 3) : 0 < U (n-2*l) := by
  have h := residual_factor hn he
  by_cases he2 : e=2
  · simp [h, he2, U_zero]
  · have hh := Nat.le_mul_of_pos_left l (show 0 < e-2 by omega)
    by_cases hb : 3 ≤ n-2*l
    · exact U_pos hb
    · have hh' := factors_of_two hl (show (e-2)*l=2 by omega)
      have he3 : e=3 := by omega
      exact (hex.elim (fun h => h (by rw [hn, he3, hh'.2])) (fun h => h he3)).elim

/-- At a fixed product, the positive expansion strictly increases with the
number of equal cycles, apart from the anomalous split at size six. -/
theorem expansion_strict {d m e l : ℕ} (hd : 0 < d) (hm : 2 ≤ m) (hl : 2 ≤ l)
    (hn : d*m=e*l) (hde : d < e) (hex : d*m ≠ 6 ∨ e ≠ 3) :
    expansion d m < expansion e l := by
  unfold expansion
  conv_rhs => rw [← hn]
  apply Finset.sum_lt_sum (fun j _ => summand_le hd hl rfl hn hde hex)
  have hpos := positive_first (show 2 ≤ e by omega) hl hn hex
  have hprod : 0 < d*m := Nat.mul_pos hd (by omega)
  refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
  by_cases hd2 : 2 ≤ d
  · have hle := summand_le (j:=1) hd hl rfl hn hde hex
    have hml : l ≤ m := by
      by_contra! h
      have A := Nat.mul_lt_mul_of_pos_left h hd
      have B := Nat.mul_le_mul_right l hde.le
      omega
    have harg := Nat.sub_le_sub_left (Nat.mul_le_mul_left 2 hml) (d*m)
    have hu : U (d*m-2*m) ≤ U (d*m-2*l) := by
      by_cases h2 : 2 ≤ d*m-2*m
      · exact U_mono h2 harg
      · have hfac := residual_factor (n:=d*m) rfl hd2
        have heq : d=2 := by
          by_contra hh
          have hbound := Nat.le_mul_of_pos_left m (show 0 < d-2 by omega)
          omega
        have hzero : d*m-2*m=0 := by simp [heq]
        simpa [hzero, U_zero] using hpos
    simp only [summand, Nat.mul_one, if_pos hd2, if_pos (show 2 ≤ e by omega), Nat.choose_one_right]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hu) (Nat.mul_lt_mul_of_pos_right hde hpos)
  · simp [summand, hd2, show 2 ≤ e by omega, Nat.mul_pos (show 0 < e by omega) hpos]

end Menage
