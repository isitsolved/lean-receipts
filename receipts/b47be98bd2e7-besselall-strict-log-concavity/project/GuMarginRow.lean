import GuMargin

/-! # An explicit remainder in the relaxed gamma transform -/
namespace GammaULC
open Finset Nat
set_option maxHeartbeats 1300000

private theorem wt_base_value (A B : ℕ) : wt A B 0 = 1 := by
  have h : ((A+B).factorial:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  simp [wt,h]

private theorem wt_unit_value (A B : ℕ) :
    wt (A+1) (B+1) 1 = ((A:ℝ)+1)*(B+1)/(A+B+1) := by
  have h : (0:ℝ) < (A+B).factorial := by exact_mod_cast Nat.factorial_pos _
  unfold wt
  rw [show A+1+(B+1)-2*1 = A+B by omega,
      show A+1+(B+1)-1 = A+B+1 by omega, Nat.factorial_succ (A+B)]
  simp only [Nat.descFactorial_one, Nat.factorial_one, Nat.cast_mul,
    Nat.cast_add,Nat.cast_one]
  field_simp

private theorem nc_unit_value (V : ℕ → ℝ) (h0 : V 0 = 0) (B : ℕ) :
    nc V 1 (B+1) = V 1 := by
  have hw : wt 1 (B+1) 1 = 1 := by
    have h := wt_unit_value 0 B
    have hp : (B:ℝ)+1 ≠ 0 := by positivity
    simpa [hp] using h
  rw [nc_eq V (show 1 < 2 by omega)]
  simp [sum_range_succ,hw,h0]

private theorem nc_margin_step (V : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k) (h0 : V 0 = 0)
    {A B : ℕ} (hs : Slope (A+B+2) V) (hAB : A ≤ B) :
    ((B:ℝ)+1)*(B+2)/(((A:ℝ)+B+2)*(A+B+1)) * V 1^2 ≤
      nc V (A+1) (B+1)^2 - nc V A (B+2) * nc V (A+2) B := by
  rw [nc_eq V (show A < A + 3 by omega), nc_eq V (show A + 2 < A + 3 by omega),
    nc_eq V (show A + 1 < A + 3 by omega)]
  have h := margin_compensated_sum (wt (A+1) (B+1)) (wt A (B+2)) (wt (A+2) B)
    V (A+3) ((A:ℝ)+B+2) (((B:ℝ)+2)/(A+1)) (by omega) h0
    (fun _ hk => wt_zero_left (by omega))
    (fun _ _ hij hj => compensated_pair hAB hij hj V hV hs)
  rw [wt_base_value,wt_unit_value] at h
  refine le_trans (le_of_eq ?_) h
  field_simp


theorem nc_margin (V : ℕ → ℝ) (hV : ∀ k, 0 ≤ V k) (h0 : V 0 = 0)
    {A B : ℕ} (hs : Slope (A+B+2) V) :
    let m := max (A+1) (B+1)
    (m:ℝ)*(m+1)/(((A:ℝ)+B+2)*(A+B+1)) * V 1^2 ≤
      nc V (A+1) (B+1)^2 - nc V A (B+2) * nc V (A+2) B := by
  dsimp only
  rcases le_total A B with h | h
  · rw [max_eq_right (by omega)]
    push_cast
    rw [show (B:ℝ)+1+1=B+2 by ring]
    exact nc_margin_step V hV h0 hs h
  · rw [max_eq_left (by omega), nc_symm V A, nc_symm V (A+2), nc_symm V (A+1),
        mul_comm (nc V (B+2) A),add_comm (A:ℝ) (B:ℝ)]
    push_cast
    rw [show (A:ℝ)+1+1=A+2 by ring]
    exact nc_margin_step V hV h0 (by rw [Nat.add_comm B A]; exact hs) h

theorem gamma_margin_relaxed (N : ℕ) (g : ℕ → ℝ) (h0 : g 0 = 0)
    (hnn : ∀ k, 0 ≤ g k)
    (hs : ∀ k : ℕ, N < k → g k = 0)
    (hex : ∀ i j : ℕ, 1 ≤ i → i < j → j < N →
      let V := fun k => g k / (((2*N).choose k : ℕ) : ℝ)
      ((2:ℝ)*N-i) * (V i * V (j+1) - V (i+1) * V j) ≤ 2 * ((j:ℝ)-i) * V i * V j)
    (i : ℕ) (hi : i + 2 ≤ 2*N) :
    let u := fun k => (gammaPoly (2*N) g).coeff k / (((2*N).choose k : ℕ) : ℝ)
    let m := max (i+1) (2*N-(i+1))
    (m:ℝ)*(m+1)/((2*(N:ℝ))*(2*N-1)) * u 1^2 ≤ u (i+1)^2 - u i * u (i+2) := by
  obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le hi
  let V : ℕ → ℝ := fun k => g k / ((2*N).choose k:ℝ)
  have hv : ∀ k, 0 ≤ V k := fun k => div_nonneg (hnn k) (by positivity)
  have hV0 : V 0 = 0 := by simp [V, h0]
  have he : Slope (2*N) V := by
    intro r j hr hj
    have hd : (0:ℝ) ≤ ((↑(2*N):ℝ)-r) :=
      sub_nonneg.mpr (by exact_mod_cast (show r ≤ 2*N by omega))
    have hd' : 0 ≤ (j:ℝ)-r := sub_nonneg.mpr (by exact_mod_cast hr.le)
    have hR := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hd') (hv r)) (hv j)
    by_cases h : r = 0 ∨ j = N
    · have hz : V r * V (j+1) = 0 := by
        rcases h with rfl|rfl
        · rw [hV0, zero_mul]
        · simp [V, hs _ (show j < j + 1 by omega)]
      rw [hz, zero_sub]
      exact (mul_nonpos_of_nonneg_of_nonpos hd
        (neg_nonpos.mpr (mul_nonneg (hv _) (hv _)))).trans hR
    push_cast
    exact hex r j (by omega) hr (by omega)
  have key := nc_margin V hv hV0 (A:=i) (B:=b) (by
    rw [show i+b+2 = 2*N by omega]; exact he)
  have hg : ∀ k, 2*N < 2*k → g k = 0 := fun k h => hs k (by omega)
  have e0 : 2*N = i + (b + 2) := by omega
  have e1 : 2*N = i + 1 + (b + 1) := by omega
  have c0 := coeff_nc (a := i) (b := b + 2) g (by rw [← e0]; exact hg)
  have c1 := coeff_nc (a := i + 1) (b := b + 1) g (by rw [← e1]; exact hg)
  have c2 := coeff_nc (a := i + 2) (b := b) g (by rw [← hb]; exact hg)
  rw [← e0] at c0
  rw [← e1] at c1
  rw [← hb] at c2
  have e : 2*N = 1 + (2*N-2+1) := by omega
  have c := coeff_nc (a:=1) (b:=2*N-2+1) g (by rw [← e]; exact hg)
  rw [← e] at c
  have d : (2:ℝ)*N = i+b+2 := by exact_mod_cast (by omega : 2*N=i+b+2)
  dsimp only at key ⊢
  rw [c0,c1,c2,c,nc_unit_value V hV0, show 2*N-(i+1) = b+1 by omega, d,
      show (i:ℝ)+b+2-1 = i+b+1 by ring]
  exact key

end GammaULC

#print axioms GammaULC.gamma_margin_relaxed
