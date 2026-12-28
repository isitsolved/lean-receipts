import PackTransfer
import PackSound
namespace Pack
open Finset BesselGeneral E
noncomputable section
set_option maxHeartbeats 2500000

private theorem comparison_core {C₁ C₂ D₀ D₁ D₂ R₀ R₁ R₂ z w t b c d : ℝ}
    (hd₁ : C₁ * D₀ = D₁) (hd₂ : C₂ * D₁ = D₂)
    (hr₁ : t * R₀ = R₁) (hr₂ : (t-1) * R₁ = R₂)
    (hp : 0 < D₂*D₁*R₁*R₀) (hz : 0 < z*t)
    (h : 0 ≤ C₂*z*(D₁*R₁*b*(D₁*R₁*b)) +
        -(C₁*w*(D₂*R₂*c*(D₀*R₀*d)))) :
    w*(t-1)/(z*t)*(c*d) ≤ b^2 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ hz,← mul_le_mul_iff_right₀ hp]
  rw [←sub_eq_add_neg,sub_nonneg] at h
  refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
  · rw [←hr₂,←hd₁]
    ring
  · rw [←hd₂,←hr₁]
    ring

theorem rstep (z : ℝ) (n : ℕ) : z * R (z+1) n = R z (n+1) := by
  unfold R
  rw [prod_range_succ',mul_comm]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero]
  congr 1
  apply prod_congr rfl
  intros
  ring

variable (p : Param)
local notation "A" => p.val
theorem to_comparison (k m : ℕ) (hm : (m:ℝ)+1 < A) (depth : ℕ)
    (hg : good (H (m+1)) depth = true) : comparison p k m := by
  let u := A - ((m:ℝ)+1)
  let a := x + c (m+1)
  have hu : 0 ≤ u := sub_nonneg.mpr hm.le
  have ha : val u k a = A := by simp [a,u]
  have hk (j : ℕ) : val u k (y+c j) = ((k+j:ℕ):ℝ) := by simp
  have h := good_nonneg _ _ hg hu (Nat.cast_nonneg k)
  let Z := (c 2*a+c 1+c 2*y)*(c 2*a+c 1+y)*(y+c 2+c (2*(m+1)))
  let W := (c 2*a+c 3+c 2*y)*(c 2*a+y)*(y+c 2+c (2*(m+1)+1))
  change 0 ≤ val u k (gap a (m+2) 1 0) * val u k Z *
    (val u k (P a (y+c 2) (m+1) (m+1)) * val u k (P a (y+c 2) (m+1) (m+1))) +
    -(val u k (gap a (m+1) 1 0) * val u k W *
      (val u k (P a (y+c 1) (m+2) (m+2)) * val u k (P a (y+c 3) m m))) at h
  rw [P_val u k p ha (hk 2),P_val u k p ha (hk 1),P_val u k p ha (hk 3)] at h
  let z := (2*A+1+2*k)*(2*A+1+k)*((k:ℝ)+2+2*((m:ℝ)+1))
  let w := (2*A+3+2*k)*(2*A+k)*((k:ℝ)+2+2*((m:ℝ)+1)+1)
  let t := A+((k:ℝ)+2)
  have hZ : val u k ((c 2*a+c 1+c 2*y)*(c 2*a+c 1+y)*(y+c 2+c (2*(m+1)))) = z := by
    simp only [vmul,vadd,vc,ha,vy,z]; push_cast; ring
  have hW : val u k ((c 2*a+c 3+c 2*y)*(c 2*a+y)*(y+c 2+c (2*(m+1)+1))) = w := by
    simp only [vmul,vadd,vc,ha,vy,w]; push_cast; ring
  rw [hZ,hW] at h
  have hp := positive p
  have ht : 0 < t := by unfold t; positivity
  have hr₁ : t * R (A+((k+3:ℕ):ℝ)) m = R (A+((k+2:ℕ):ℝ)) (m+1) := by
    convert rstep t m using 1 <;> unfold t <;> push_cast <;> ring_nf
  have hr₂ : (t-1) * R (A+((k+2:ℕ):ℝ)) (m+1) = R (A+((k+1:ℕ):ℝ)) (m+2) := by
    convert rstep (t-1) (m+1) using 1 <;> unfold t <;> push_cast <;> ring_nf
  have hp₀ := rpos (show 0 < A+((k+3:ℕ):ℝ) by positivity) m
  have hp₁ := rpos (show 0 < A+((k+2:ℕ):ℝ) by positivity) (m+1)
  have hz : 0 < z*t := by unfold z; positivity
  have he : Bessel.lambda A ((k:ℝ)+2) ((m:ℝ)+1) = w*(t-1)/(z*t) := by
    unfold Bessel.lambda Bessel.X Bessel.Y w z t
    congr 1 <;> ring
  rw [comparison,he]
  exact comparison_core (ratio_val u k p ha m) (ratio_val u k p ha (m+1)) hr₁ hr₂
    (mul_pos (mul_pos (mul_pos (dpos hp _) (dpos hp _)) hp₁) hp₀) hz h
end
end Pack
#print axioms Pack.to_comparison
