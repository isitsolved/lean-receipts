import QiSquare
import QiTail

/-! Identification of the Stieltjes integrals with the actual normalized remainders. -/
open Filter Real Set MeasureTheory
open scoped Topology Interval
noncomputable section
namespace QiSine
set_option maxHeartbeats 3200000

def clip (x : ℝ) := min (1/2) |x|
theorem clip_range (x : ℝ) : InRange (clip x) := by
  have h : 0 ≤ clip x := by unfold clip; positivity
  have k : clip x ≤ 1/2 := min_le_left _ _
  unfold InRange
  nlinarith

theorem mcontinuous (n : ℕ) : ContinuousAt (M n) 0 := by
  have h : Continuous (fun x => M n (clip x)) := by
    unfold M I
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    have hw : Continuous (fun p : (ℝ × ℝ) × ℝ => w n (p.1.2,p.2)) :=
      (cw n).comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2,p.2)) by fun_prop)
    have hu : Continuous (fun p : (ℝ × ℝ) × ℝ => u (p.1.2,p.2)) :=
      cu.comp (show Continuous (fun p : (ℝ × ℝ) × ℝ => (p.1.2,p.2)) by fun_prop)
    exact hw.div (continuous_const.sub ((show Continuous
      (fun p : (ℝ × ℝ) × ℝ => (clip p.1.1)^2) by unfold clip; fun_prop).mul hu))
      (fun p => (denom (clip_range _) _ _).ne')
  apply h.continuousAt.congr
  filter_upwards [continuous_abs.continuousAt
    (Iio_mem_nhds (show |(0:ℝ)| < 1/2 by norm_num))] with x hx
  have hh : |x| < 1/2 := hx
  unfold M v clip
  simp only [min_eq_right hh.le, sq_abs]

theorem mbase {x : ℝ} (hx : InRange x) : M 0 x = C₀ * QiGeneral.G 1 x := by
  by_cases hz : x = 0
  · subst x
    simp [M, I, v, w, C₀, QiGeneral.G, QiGeneral.aZero]
  have hp (s : ℝ) (hs : s ∈ [[(0:ℝ),1]]) : 0 < 1-(x*s)^2 := by
    rw [uIcc_of_le zero_le_one] at hs
    rw [mul_pow]
    have hu := mul_le_mul_of_nonneg_left (pow_le_one₀ hs.1 hs.2 (n := 2)) (sq_nonneg x)
    unfold InRange at hx
    linarith
  have hd (s : ℝ) (hs : s ∈ [[(0:ℝ),1]]) :
      HasDerivAt (fun t => arcsin (x*t)/x) (1/√(1-(x*s)^2)) s := by
    have h := hp s hs
    have hm : x*s ≠ -1 := by intro e; rw [e] at h; norm_num at h
    have hn : x*s ≠ 1 := by intro e; rw [e] at h; norm_num at h
    convert (((Real.hasDerivAt_arcsin hm hn).comp s ((hasDerivAt_id' s).const_mul x)).div_const x)
      using 1
    field_simp
  have hi : ContinuousOn (fun s : ℝ => 1/√(1-(x*s)^2)) [[(0:ℝ),1]] :=
    continuousOn_const.div (by fun_prop) (fun s hs => (sqrt_pos.mpr (hp s hs)).ne')
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun s => 1/√(1-(x*s)^2)) hd hi.intervalIntegrable
  simp at he
  have ha : QiGeneral.G 1 x = Real.arcsin x / x := by
    simp [QiGeneral.G, QiGeneral.A, dslope_of_ne _ hz, slope_def_field]
  rw [ha, ← he, ← intervalIntegral.integral_const_mul]
  unfold M I
  apply intervalIntegral.integral_congr
  intro s hs
  rw [uIcc_of_le zero_le_one] at hs
  simpa [v, w, u, div_eq_mul_inv] using inner hx s hs

def J (n : ℕ) := QiGeneral.shifted (QiGeneral.G 1) (2*n)

theorem Jrec (n : ℕ) (x : ℝ) : J n x = J n 0 + x^2 * J (n+1) x := by
  have h := sub_smul_dslope (J n) 0 x
  have h' := sub_smul_dslope (dslope (J n) 0) 0 x
  have ho : dslope (J n) 0 0 = 0 := by
    rw [← QiGeneral.C0 (dslope (J n) 0), J, QiGeneral.Cslope
      (QiGeneral.shiftedAn (QiGeneral.gAn 1) _), QiGeneral.Cshift (QiGeneral.gAn 1)]
    exact QiGeneral.oddC (by decide) n
  rw [sub_zero, smul_eq_mul] at h
  rw [sub_zero, smul_eq_mul, ho, sub_zero] at h'
  have he : J (n+1) = dslope (dslope (J n) 0) 0 := by
    unfold J
    rw [show 2*(n+1)=2*n+2 by omega]
    rfl
  rw [he, sq, mul_assoc, h', h]
  ring

theorem eqJ (n : ℕ) {x : ℝ} (hx : InRange x) : M n x = C₀ * J n x := by
  induction n generalizing x with
  | zero => exact mbase hx
  | succ n ih =>
    have he (y : ℝ) (hy : InRange y) (hn : y ≠ 0) :
        M (n+1) y = C₀ * J (n+1) y := by
      have hh := ih hy
      rw [mrec n hy, Jrec n y, ← mzero n, ih inzero] at hh
      apply mul_left_cancel₀ (pow_ne_zero 2 hn)
      linear_combination hh
    by_cases hz : x = 0
    · subst x
      have h₁ := (mcontinuous (n+1)).continuousWithinAt (s := Ioi 0)
      have hJ : ContinuousAt (J (n+1)) 0 :=
        (QiGeneral.shiftedAn (QiGeneral.gAn 1) _).continuousAt
      have h₂ := (continuousAt_const (y := C₀) |>.mul hJ).continuousWithinAt (s := Ioi 0)
      apply tendsto_nhds_unique h₁
      apply h₂.congr'
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with y hy
      exact (he y (by unfold InRange; nlinarith [hy.1,hy.2]) hy.1.ne').symm
    · exact he x hx hz

theorem normalized (n : ℕ) {x : ℝ} (hx : InRange x) :
    QiGeneral.R 1 n x = M n x / P n := by
  have hg : J n 0 = QiGeneral.g 1 n := by
    rw [← QiGeneral.C0 (J n), J, QiGeneral.Cshift (QiGeneral.gAn _), Nat.add_zero]
    rfl
  rw [eqJ n hx, ← mzero n, eqJ n inzero, hg]
  have hc := cpos
  have hp := QiGeneral.gpos (show 0 < 1 by decide) n
  change (QiGeneral.g 1 n)⁻¹ * J n x = _
  field_simp

end QiSine

