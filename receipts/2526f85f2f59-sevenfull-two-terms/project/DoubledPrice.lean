import SmallScan
import StepCharge

/-! A jump of length t covers price p_a for its initial threshold
and twice p_a for each of its remaining t-1 thresholds. -/
noncomputable section
namespace Prizmic.Small

theorem short_ratio {R a b : ℕ} (hr : 6 ≤ R) (ha : 0 < a) (hb : 0 < b)
    (hc : cost R a b ≤ 1) : b < 2*a := by
  have hr' : (6:ℝ) ≤ R := by exact_mod_cast hr
  have h₁ : (71:ℝ) ≤ 2*(R:ℝ)^2-1 := by linarith only [hr',sq_nonneg ((R:ℝ)-6)]
  have h₂ := (mul_le_mul_of_nonneg_right h₁ (sq_nonneg ((b:ℝ)-a))).trans
    (gap_budget ha hb hc)
  by_contra! hn
  have h₃ : 2*(a:ℝ) ≤ b := by exact_mod_cast hn
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have h₄ : (a:ℝ)+b ≤ 3*((b:ℝ)-a) := by linarith only [h₃]
  have hp : (0:ℝ) < (b:ℝ)-a := by linarith only [h₃,ha']
  linarith only [h₂,pow_le_pow_left₀ (by positivity) h₄ 2,pow_pos hp 2]

private theorem poly {a b : ℕ} (hlt : a < b) (hb : b < 2*a) :
    (2*((b:ℝ)-a)-1)*(4*((a:ℝ)+b)^2+((b:ℝ)-a)^2) ≤
      ((b:ℝ)-a)^2*(16*(a:ℝ)^2+16*a+5) := by
  by_cases he : b=a+1
  · rw [he,Nat.cast_add,Nat.cast_one]; exact le_of_eq (by ring)
  have h₁ : (a:ℝ)+2 ≤ b := by exact_mod_cast (by omega : a+2 ≤ b)
  have h₂ : 0 ≤ 8*(a:ℝ)^2*((b:ℝ)-a-1)-8*a*((b:ℝ)-a)-5*((b:ℝ)-a)^2 := by
    by_cases h : b=a+2
    · have ha : (3:ℝ) ≤ a := by exact_mod_cast (by omega : 3 ≤ a)
      rw [h]
      push_cast
      linarith only [ha,sq_nonneg ((a:ℝ)-3)]
    have ht : (2:ℝ) ≤ (b:ℝ)-a-1 := by
      have h₃ : (a:ℝ)+3 ≤ b := by exact_mod_cast (by omega : a+3 ≤ b)
      linarith only [h₃]
    have hu : (b:ℝ)-a ≤ a := by
      have : (b:ℝ) ≤ 2*a := by exact_mod_cast hb.le
      linarith only [this]
    have hl : (0:ℝ) ≤ (b:ℝ)-a := by linarith only [h₁]
    linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg (a:ℝ)),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg a),
      pow_le_pow_left₀ hl hu 2,sq_nonneg (a:ℝ)]
  have h₃ : (0:ℝ) ≤ (b:ℝ)-a-1 := by linarith only [h₁]
  linarith only [mul_nonneg h₃ h₂]

theorem doubled_price {R a b : ℕ} (hr : 6 ≤ R) (ha : 0 < a) (hlt : a < b)
    (hc : cost R a b ≤ 1) :
    (2*((b:ℝ)-a)-1)*stepCost R a ≤ cost R a b := by
  have hb := Nat.lt_trans ha hlt
  have ha' : (0:ℝ) < a := by exact_mod_cast ha
  have h := poly hlt (short_ratio hr ha hb hc)
  refine le_trans ?_ (cost_bounds R ha hb).1
  unfold stepCost
  rw [← mul_div_assoc]
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg (R:ℝ))]

theorem basic_fee (R d : ℕ) :
    ((2000*R^2/(16*d^2+16*d+5):ℕ):ℝ) ≤ 1000 * stepCost R d := by
  have h := Nat.div_mul_le_self (2000*R^2) (16*d^2+16*d+5)
  unfold stepCost
  rw [← mul_div_assoc]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [show 1000*(2*(R:ℝ)^2)=2000*(R:ℝ)^2 by ring]
  exact_mod_cast h

theorem fee_pos {R d : ℕ} (k : ℕ) (hr : 6 ≤ R) (hd : d ≤ 34) :
    0 < fee R d k := by
  unfold fee
  apply Nat.mul_pos (by split <;> omega)
  apply Nat.div_pos
  · have h₁ := Nat.pow_le_pow_left hr 2
    have h₂ := Nat.pow_le_pow_left hd 2
    omega
  · omega

end Prizmic.Small
end
#print axioms Prizmic.Small.doubled_price

