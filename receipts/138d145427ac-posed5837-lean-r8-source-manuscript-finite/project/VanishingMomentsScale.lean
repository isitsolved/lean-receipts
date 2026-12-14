import VanishingMomentsWindow

/-! §9. The high derivative contribution is smaller than any prescribed
exponential, apart from the displayed low-order prefactor. -/
noncomputable section
namespace Trinomial.VanishingMoments

theorem tail_scale {n H : ℕ} {C L : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hh : 20 ≤ H) (hn : H^2 ≤ n) (ht : 2*C*Real.exp (4*L) ≤ H) :
    (2/(n:ℝ))^(H/2-4)*(C^H*(C*H)^(H/2)) ≤
      C^H*(C*H)^4*Real.exp (-L*H) := by
  let m := H/2-4
  have hp : 0 < (H:ℝ) := by exact_mod_cast (show 0 < H by omega)
  have hn' : (H:ℝ)^2 ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℝ) := (by positivity : 0 < (H:ℝ)^2).trans_le hn'
  have h1 : 2/n*(C*H) ≤ Real.exp (-(4*L)) := by
    rw [Real.exp_neg,← one_div,div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hn0 (Real.exp_pos _)).mpr
    nlinarith [mul_le_mul_of_nonneg_right ht hp.le]
  have he : (2/n*(C*H))^m ≤ Real.exp (-L*H) := by
    refine (pow_le_pow_left₀ (by positivity) h1 m).trans ?_
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hx : (H:ℝ) ≤ 4*m := by exact_mod_cast (show H ≤ 4*m by unfold m; omega)
    nlinarith
  have hid : (C*(H:ℝ))^(H/2) = (C*H)^4*(C*H)^m := by
    rw [← pow_add,show 4+m = H/2 by unfold m; omega]
  rw [hid]
  convert! mul_le_mul_of_nonneg_left he (show 0 ≤ C^H*(C*H)^4 by positivity) using 1
  simp only [mul_pow]
  unfold m
  ring

#print axioms tail_scale
end Trinomial.VanishingMoments
