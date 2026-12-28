import LargeJump

/-!
Adjacent-step charges for the class-size bound in Section 3.
This file also covers all jumps of length at least two,
including jumps that cross several chargeable cuts.
-/
noncomputable section
namespace Prizmic

def stepCost (R i : ℕ) : ℝ := 2*(R:ℝ)^2 / (16*(i:ℝ)^2 + 16*i + 5)

theorem step_nonneg (R i : ℕ) : 0 ≤ stepCost R i := by
  unfold stepCost
  positivity

theorem step_decreases (R : ℕ) {i j : ℕ} (h : i ≤ j) :
    stepCost R j ≤ stepCost R i := by
  have h' : (i:ℝ) ≤ j := by exact_mod_cast h
  unfold stepCost
  apply div_le_div_of_nonneg_left (by positivity) (by positivity)
  linarith only [h', pow_le_pow_left₀ (Nat.cast_nonneg i) h' 2]

theorem class_decreases (R : ℕ) {i j : ℕ} (hi : 1 ≤ i) (h : i ≤ j) :
    (j:ℝ)*stepCost R j ≤ (i:ℝ)*stepCost R i := by
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
  have h' : (i:ℝ) ≤ j := by exact_mod_cast h
  have h₁ : (0:ℝ) ≤ 16*(i:ℝ)*j-5 := by
    have h₂ := mul_le_mul hi' (hi'.trans h') (by norm_num) (Nat.cast_nonneg i)
    linarith only [h₂]
  unfold stepCost
  rw [← mul_div_assoc, ← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (sq_nonneg (R:ℝ)) (mul_nonneg (sub_nonneg.mpr h') h₁)]

theorem class_above_one {R : ℕ} (hR : 10 ≤ R) :
    ((R+1:ℕ):ℝ)*stepCost R (R+1) > 1 := by
  have hr : (10:ℝ) ≤ R := by exact_mod_cast hR
  have hd := sub_nonneg.mpr hr
  unfold stepCost
  rw [← mul_div_assoc, Nat.cast_add, Nat.cast_one]
  apply (lt_div_iff₀ (by positivity)).mpr
  linarith only [hd, sq_nonneg ((R:ℝ)-10), pow_nonneg hd 3]

theorem class_difference (R i : ℕ) :
    (i:ℝ)*stepCost R i ≤ stepCost R i + ((i+1:ℕ):ℝ)*stepCost R (i+1) := by
  rw [← sub_le_iff_le_add', ← sub_one_mul]
  unfold stepCost
  rw [← mul_div_assoc, ← mul_div_assoc, Nat.cast_add, Nat.cast_one]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_nonneg (sq_nonneg (R:ℝ)) (Nat.cast_nonneg i), sq_nonneg (R:ℝ)]

theorem step_charge {R a b : ℕ} (hR : 10 ≤ R) (ha : 0 < a) (hab : a ≤ b)
    (hc : cost R a b ≤ 1) : ((b:ℝ)-a)*stepCost R a ≤ cost R a b := by
  have hb : 0 < b := by omega
  have hal : (0:ℝ) < a := by exact_mod_cast ha
  have hbl : (0:ℝ) < b := by exact_mod_cast hb
  by_cases he : a = b
  · subst b
    simpa using cost_nonneg R ha ha
  have hlt : (a:ℝ) < b := by exact_mod_cast (by omega : a < b)
  have hd : 4*((a:ℝ)+b)^2 + ((b:ℝ)-a)^2 ≤
      ((b:ℝ)-a)*(16*(a:ℝ)^2+16*a+5) := by
    by_cases he' : b = a+1
    · rw [he', Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    have h₂ : (a:ℝ)+2 ≤ b := by exact_mod_cast (by omega : a+2 ≤ b)
    have hrat : (3:ℝ)*b ≤ 4*a := by exact_mod_cast (ratio_bound hR ha hb hc).le
    have hsum : (3:ℝ)*((a:ℝ)+b) ≤ 7*a := by linarith only [hrat]
    have hdiff : (3:ℝ)*((b:ℝ)-a) ≤ a := by linarith only [hrat]
    have hu : (0:ℝ) ≤ (b:ℝ)-a := sub_nonneg.mpr hlt.le
    have h₃ := pow_le_pow_left₀ (by positivity) hsum 2
    have h₄ := pow_le_pow_left₀ (by positivity) hdiff 2
    have h₅ := mul_le_mul_of_nonneg_right h₂
      (show (0:ℝ) ≤ 16*(a:ℝ)^2+16*a+5 by positivity)
    linarith only [h₃,h₄,h₅,hal,sq_nonneg (a:ℝ)]
  refine le_trans ?_ (cost_bounds R ha hb).1
  unfold stepCost
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  have hu := sub_nonneg.mpr hlt.le
  linarith only [mul_le_mul_of_nonneg_left hd (mul_nonneg hu (sq_nonneg (R:ℝ)))]

end Prizmic
end

#print axioms Prizmic.class_difference
#print axioms Prizmic.class_above_one
#print axioms Prizmic.step_charge
