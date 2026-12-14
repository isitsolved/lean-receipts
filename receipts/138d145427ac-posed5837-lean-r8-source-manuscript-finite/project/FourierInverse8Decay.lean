import FourierInverse8Rec

/-! §9. Uniform power decay of the individual Fourier layers. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

lemma lc_step (H : ℕ) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (n : ℤ) :
    |(n:ℝ)| * ‖lc (H+1) y n‖ ≤
      ((H:ℝ)+2)*‖lc H y (n-1)‖ + ‖lc H y n‖ := by
  have h := congrArg norm (lc_succ H hy n)
  rw [norm_mul,show (n:ℂ) = ((n:ℝ):ℂ) by simp,Complex.norm_real,Real.norm_eq_abs] at h
  rw [h]
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,show (H:ℂ)+1+y = (((H:ℝ)+1+y:ℝ):ℂ) by push_cast;rfl,
    Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hy,abs_of_nonneg (by positivity)]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    (mul_le_of_le_one_left (norm_nonneg _) hy')

lemma lc_weight (B m H : ℕ) (hm : m ≤ H) (hB : H ≤ B) {y : ℝ}
    (hy : 0 ≤ y) (hy' : y ≤ 1) (n : ℤ) (hn : (m:ℝ) ≤ |(n:ℝ)|) :
    (|(n:ℝ)|-m)^m * ‖lc H y n‖ ≤ (2:ℝ)^B*4*(B+2:ℝ)^m := by
  induction m generalizing H n with
  | zero =>
    rw [pow_zero,one_mul,pow_zero,mul_one]
    exact (lc_bound H hy hy' n).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hB) (by norm_num))
  | succ m ih =>
    obtain ⟨H,rfl⟩ : ∃ H', H = H'+1 := ⟨H-1,by omega⟩
    let w := |(n:ℝ)| - (m+1:ℕ)
    have hw : 0 ≤ w := sub_nonneg.mpr hn
    let R := (2:ℝ)^B*4*(B+2:ℝ)^m
    have hR : 0 ≤ R := by unfold R;positivity
    have hl (j : ℤ) (hj : w ≤ |(j:ℝ)|-m) : w^m * ‖lc H y j‖ ≤ R := by
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw hj m) (norm_nonneg _)).trans
        (ih H (by omega) (by omega) j (by linarith))
    have h0 := hl n (by unfold w;push_cast;linarith)
    have h1 := hl (n-1) (by
      have ha := abs_sub_abs_le_abs_sub (n:ℝ) ((n:ℝ)-1)
      rw [sub_sub_cancel,abs_one] at ha
      unfold w;push_cast;linarith)
    have hq : (H:ℝ)+1 ≤ B := by exact_mod_cast hB
    calc
      _ = w^m * (w * ‖lc (H+1) y n‖) := by rw [pow_succ,mul_assoc]
      _ ≤ w^m * (((H:ℝ)+2)*‖lc H y (n-1)‖ + ‖lc H y n‖) :=
        mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right
          (show w ≤ |(n:ℝ)| from sub_le_self _ (by positivity)) (norm_nonneg _)).trans
            (lc_step H hy hy' n)) (pow_nonneg hw _)
      _ = ((H:ℝ)+2) * (w^m * ‖lc H y (n-1)‖) + w^m * ‖lc H y n‖ := by ring
      _ ≤ ((H:ℝ)+2)*R + R := add_le_add (mul_le_mul_of_nonneg_left h1 (by positivity)) h0
      _ = ((H:ℝ)+1+2)*R := by ring
      _ ≤ ((B:ℝ)+2)*R := mul_le_mul_of_nonneg_right (by linarith) hR
      _ = _ := by unfold R;rw [pow_succ];ring

def layerCost (H m : ℕ) := (2:ℝ)^H * 4 * (2*((H:ℝ)+2))^m

lemma lc_decay (H m : ℕ) (hm : m ≤ H) {y : ℝ} (hy : 0 ≤ y) (hy' : y ≤ 1) (n : ℤ) :
    ‖lc H y (n-1)‖ ≤ layerCost H m / (1+|(n:ℝ)|)^m := by
  rw [le_div_iff₀ (by positivity),mul_comm]
  unfold layerCost
  by_cases hn : 1+|(n:ℝ)| ≤ 2*((H:ℝ)+2)
  · rw [mul_comm ((2:ℝ)^H * 4)]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hn m) (lc_bound H hy hy' _)
      (norm_nonneg _) (by positivity)
  have h : 1+|(n:ℝ)| ≤ 2*(|((n-1:ℤ):ℝ)|-m) := by
    have ha := abs_sub_abs_le_abs_sub (n:ℝ) ((n:ℝ)-1)
    rw [sub_sub_cancel,abs_one] at ha
    have hm' : (m:ℝ) ≤ H := by exact_mod_cast hm
    push_cast
    linarith
  have he := lc_weight H m H hm le_rfl hy hy' (n-1) (by linarith [abs_nonneg (n:ℝ)])
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h m) (norm_nonneg _)).trans
  rw [mul_pow,mul_assoc,mul_pow]
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ (2:ℝ)^m by positivity)).trans
  exact le_of_eq (by ring)

#print axioms lc_decay
end Trinomial.LogMultiplier
