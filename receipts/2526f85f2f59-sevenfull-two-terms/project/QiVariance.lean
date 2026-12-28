import QiSquare

/-! Supporting quadratics for ratios of Stieltjes transforms. -/
open Set Real
noncomputable section
namespace QiSine
set_option maxHeartbeats 3500000

theorem identity (n : ℕ) (x r q : ℝ) (hx : InRange x) :
    I (fun p => w n p*(g x p)^2 + r*w n p - q*v (n+1) x p) =
      T n x + r*P n - q*M (n+1) x := by
  have h : Continuous (fun p => w n p * (g x p)^2) := (cw n).mul ((cg hx).pow _)
  erw [Isub (h.add (continuous_const.mul (cw n))) (continuous_const.mul (cv _ hx)),
    Iadd h (continuous_const.mul (cw n)), Iscale, Iscale]
  rfl

theorem variance (n : ℕ) {x : ℝ} (hx : InRange x) :
    M (n+1) x ^ 2 < P n * T n x := by
  let a := M (n+1) x / P n
  have hg : ∃ t ∈ Icc (0:ℝ) 1, 0 < t ∧ g x (1,t) ≠ a := by
    by_cases hh : g x (1,1) = a
    · refine ⟨1/2, by norm_num, by norm_num, ?_⟩
      rw [← hh]
      norm_num [g, u, U, D]
      unfold InRange at hx
      have h₁ : 0 < 1-x^2 := by linarith
      have h₂ : 0 < 1-x^2*(1/2) := by linarith
      have h₃ : 0 < 2-x^2 := by linarith
      field_simp [h₃.ne']
      linarith
    · exact ⟨1, by norm_num, zero_lt_one, hh⟩
  let f : F := fun p => w n p * (g x p-a)^2
  have hf : Continuous f := (cw n).mul (((cg hx).sub continuous_const).pow _)
  have hi : 0 < I f := by
    apply Ipos hf (fun p => mul_nonneg (wn _ _) (sq_nonneg _))
    obtain ⟨t,ht,ht',ht''⟩ := hg
    exact ⟨t,ht,mul_pos (wp _ ht') (sq_pos_of_ne_zero (sub_ne_zero.mpr ht''))⟩
  have he : f = (fun p => w n p * (g x p)^2 + a^2*w n p - (2*a)*v (n+1) x p) := by
    funext p
    unfold f
    rw [v_succ]
    ring
  rw [he, identity n x _ _ hx] at hi
  have hp := pp n
  unfold a at hi
  field_simp at hi
  nlinarith

theorem tangent (n : ℕ) {x y : ℝ} (hx : InRange x) (hy : InRange y) :
    M (n+1) y ^ 2 ≤ M (n+1) x * (M (n+1) y + (y^2-x^2)*T n y) := by
  let a := M (n+1) y / M (n+1) x
  have h₀ : ∀ p, 0 ≤ v (n+1) y p + (y^2-x^2) * (w n p * (g y p)^2) +
      a^2 * v (n+1) x p - (2*a)*v (n+1) y p := by
    intro p
    have hn : 0 ≤ v (n+1) x p := div_nonneg (wn _ _) (denom hx _ _).le
    have dx : 0 < 1-x^2*u p := denom hx _ _
    have dy : 0 < 1-y^2*u p := denom hy _ _
    have he : v (n+1) y p = v (n+1) x p * (1+(y^2-x^2)*g y p) := by
      have hd : 1+(y^2-x^2)*g y p = (1-x^2*u p)/(1-y^2*u p) := by
        unfold g
        rw [← mul_div_assoc, eq_div_iff dy.ne', add_mul, div_mul_cancel₀ _ dy.ne']
        ring
      rw [hd]
      unfold v
      rw [← mul_div_assoc, div_mul_cancel₀ _ dx.ne']
    have hi : w n p * (g y p)^2 = v (n+1) y p * g y p := by rw [v_succ]; ring
    rw [hi, he]
    convert mul_nonneg hn (sq_nonneg (1+(y^2-x^2)*g y p-a)) using 1
    ring
  have h := Inonneg (f := fun p => v (n+1) y p + (y^2-x^2) * (w n p * (g y p)^2) +
      a^2 * v (n+1) x p - (2*a)*v (n+1) y p) h₀
  have ct : Continuous (fun p => w n p * (g y p)^2) := (cw n).mul ((cg hy).pow _)
  have h₁ : Continuous (fun p => v (n+1) y p + (y^2-x^2)*(w n p*(g y p)^2)) :=
    (cv (n+1) hy).add (continuous_const.mul ct)
  have h₂ : Continuous (fun p => a^2 * v (n+1) x p) := continuous_const.mul (cv _ hx)
  erw [Isub (h₁.add h₂) (continuous_const.mul (cv _ hy)), Iadd h₁ h₂,
      Iadd (cv _ hy) (continuous_const.mul ct), Iscale, Iscale, Iscale] at h
  change 0 ≤ M (n+1) y + (y^2-x^2)*T n y + a^2 * M (n+1) x - 2*a * M (n+1) y at h
  have hp := mp (n+1) hx
  unfold a at h
  field_simp at h
  nlinarith

def ratio (n : ℕ) (x : ℝ) := M n x / M (n+1) x
def slope (n : ℕ) (x : ℝ) := 1 - P n*T n x / (M (n+1) x)^2

theorem slope_neg (n : ℕ) {y : ℝ} (hy : InRange y) : slope n y < 0 := by
  unfold slope
  have hp := mp (n+1) hy
  exact sub_neg.mpr ((one_lt_div (by positivity)).mpr (variance n hy))

theorem support (n : ℕ) {x y : ℝ} (hx : InRange x) (hy : InRange y) :
    ratio n x ≤ ratio n y + slope n y * (x^2-y^2) := by
  unfold ratio slope
  rw [mrec n hx, mrec n hy]
  have hp := mp (n+1) hx
  have hp' := mp (n+1) hy
  have hn := pp n
  field_simp
  linear_combination P n * tangent n hx hy

end QiSine

