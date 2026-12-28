import QiArc

/-! The ninth conjecture follows from strict positivity of a variance. -/
open Set Real MeasureTheory
noncomputable section
namespace QiArc
set_option maxHeartbeats 2500000

theorem variance (n : ℕ) (x : ℝ) : (2*(n:ℝ)+1) * M (n+1) x ^ 2 < N (n+1) x := by
  let c := (2*(n:ℝ)+1) * M (n+1) x
  have hc : c < 1/(1+x^2) := by
    have hm := mlt n x
    have he := mrec n x
    have hs : (1+x^2) * M (n+1) x < 1/(2*(n:ℝ)+1) := by linarith
    rw [lt_div_iff₀ (by positivity)] at hs ⊢
    unfold c
    linear_combination hs
  let u (t : ℝ) := W (n+1) x t - (2*c) * w (n+1) x t + c^2 * t^(2*n)
  have hu (t : ℝ) : u t = t^(2*n) * (t^2/(1+x^2*t^2) - c)^2 := by
    unfold u W w
    rw [show 2*(n+1)=2*n+2 by omega, pow_add, pow_add]
    field_simp
    ring
  have hp : 0 < ∫ t in (0:ℝ)..1, u t := by
    have hw := cw (n+1) x
    have hW := cW (n+1) x
    refine intervalIntegral.integral_pos zero_lt_one
      (show Continuous u by unfold u; fun_prop).continuousOn ?_ ?_
    · intro t ht
      rw [hu]
      exact mul_nonneg (pow_nonneg ht.1.le _) (sq_nonneg _)
    · refine ⟨1, right_mem_Icc.mpr zero_le_one, ?_⟩
      rw [hu]
      simp only [one_pow,mul_one,one_mul]
      exact pow_pos (sub_pos.mpr hc) _
  have ht := (show Continuous (fun t : ℝ => t^(2*n)) by fun_prop).intervalIntegrable
    (μ := volume) (0:ℝ) 1
  unfold u at hp
  rw [intervalIntegral.integral_add
      ((iW (n+1) x).sub ((iw (n+1) x).const_mul _)) (ht.const_mul _),
      intervalIntegral.integral_sub (iW (n+1) x) ((iw (n+1) x).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      imonomial] at hp
  change 0 < N (n+1) x - 2*c * M (n+1) x + c^2 * (1/(2*(n:ℝ)+1)) at hp
  have he : c^2 * (1/(2*(n:ℝ)+1)) = c * M (n+1) x := by
    unfold c
    field_simp
  rw [he] at hp
  unfold c at hp
  linarith

theorem ratio_eq (n : ℕ) :
    (fun x => A n x / A (n+1) x) =
      (fun x => ((M (n+1) x)⁻¹ - (2*(n:ℝ)+1)*x^2) / (2*((n:ℝ)+1)+1)) := by
  funext x
  have hm := mpos (n+1) x
  unfold A
  rw [Nat.cast_succ]
  have hr := mrec n x
  rw [eq_div_iff (by positivity)] at hr
  field_simp
  linear_combination hr

theorem ninth_deriv (n : ℕ) {x : ℝ} (hx : 0 < x) :
    0 < deriv (fun y => A n y / A (n+1) y) x := by
  rw [ratio_eq]
  have hm := mpos (n+1) x
  have hd := (((mder (n+1) x).inv hm.ne').sub
    (((hasDerivAt_id' x).pow 2).const_mul (2*(n:ℝ)+1))).div_const (2*((n:ℝ)+1)+1)
  erw [hd.deriv]
  apply div_pos _ (by positivity)
  norm_num
  field_simp
  nlinarith [mul_lt_mul_of_pos_left (variance n x) hx]

theorem ninth_conjecture (n : ℕ) :
    StrictMonoOn (fun x => A n x / A (n+1) x) (Ioi (0:ℝ)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioi _)
  · intro x _
    exact ((((mder n x).const_mul _).continuousAt).div
      ((mder (n+1) x).const_mul _).continuousAt (apos (n+1) x).ne').continuousWithinAt
  · exact fun x hx => ninth_deriv n (interior_subset hx)

end QiArc
#print axioms QiArc.A_exact
#print axioms QiArc.ninth_deriv
#print axioms QiArc.ninth_conjecture

