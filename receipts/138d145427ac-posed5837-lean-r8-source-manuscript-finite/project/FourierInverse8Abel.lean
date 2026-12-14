import FourierInverse8

/-! §9. Abel limits of the logarithmic Fourier multiplier. -/
noncomputable section
open Real Filter Topology MeasureTheory AddCircle
open scoped ComplexConjugate
namespace Trinomial.LogMultiplier
local instance : Fact (0 < (1:ℝ)) := ⟨by norm_num⟩

lemma sum_damp (l : ℝ) (H : ℕ) (n : ℤ) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    ∑' j, damp r j * coeff l H (n-j) =
    fourierCoeff (fun x => angular l H x * (symbol (r * phase x) : ℂ)) n := by
  let F := fun j (x : Tor) => damp r j * (fourier (-(n-j)) x * angular l H x)
  let f := fun x : Tor => fourier (-n) x * (angular l H x * (symbol (r*phase x):ℂ))
  have hs : Summable (fun j : ℤ => r^j.natAbs * ‖angular l H‖) := by
    rw [summable_int_iff_summable_nat_and_neg]
    constructor <;> simpa using (summable_geometric_of_lt_one hr hr').mul_right ‖angular l H‖
  have hi := hasSum_integral_of_dominated_convergence (μ:=haarAddCircle) (F:=F) (f:=f)
    (fun j (_ : Tor) => r^j.natAbs * ‖angular l H‖)
    (fun j => (show Continuous (F j) by unfold F; fun_prop).aestronglyMeasurable)
    (fun j => Eventually.of_forall fun x => by
      simp only [F,norm_mul,norm_fourier,one_mul]
      exact mul_le_mul (damp_bound hr j) ((angular l H).norm_coe_le_norm x)
        (norm_nonneg _) (by positivity)) (Eventually.of_forall fun _ => hs)
    (integrable_const _) (Eventually.of_forall fun x => by
      unfold f
      rw [←mul_assoc]
      refine ((damp_series hr hr' x).mul_left (fourier (-n) x * angular l H x)).congr_fun ?_
      · intro j
        unfold F
        rw [show -(n-j) = -n+j by ring,fourier_add]
        ring
      )
  simpa only [F,f,coeff,fourierCoeff,smul_eq_mul,integral_const_mul] using hi.tsum_eq

lemma log_x_bound {x : ℝ} (hx : 0 < x) (h : x ≤ 2) : x * |log x| ≤ 2 := by
  rcases le_total 0 (log x) with hl|hl
  · rw [abs_of_nonneg hl]
    exact (mul_le_mul_of_nonneg_left ((log_le_sub_one_of_pos hx).trans
      (show x - 1 ≤ 1 by linarith)) hx.le).trans (by linarith)
  · rw [abs_of_nonpos hl,←log_inv]
    apply (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hx)) hx.le).trans
    rw [mul_sub,mul_inv_cancel₀ hx.ne']
    linarith

lemma radial_distance {z : ℂ} (hz : ‖z‖ = 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    0 < ‖1-r*z‖ ∧ ‖1-r*z‖ ≤ 2 ∧ ‖z-1‖ ≤ 2 * ‖1-r*z‖ := by
  have hl := norm_sub_norm_le (1:ℂ) (r*z)
  have hu := norm_sub_le (1:ℂ) (r*z)
  have ht := norm_sub_le_norm_sub_add_norm_sub z (r*z) 1
  have hs : ‖z-r*z‖ = 1-r := by
    rw [← one_sub_mul, norm_mul, hz,mul_one,←Complex.ofReal_one,←Complex.ofReal_sub,
      Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by linarith)]
  simp only [norm_one,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr,hz,
    mul_one] at hl hu
  rw [hs,norm_sub_rev (↑r*z) 1] at ht
  exact ⟨by linarith,by linarith,by linarith⟩

lemma bound_angular (l : ℝ) {H : ℕ} (hH : 0 < H) (x : Tor) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) :
    ‖angular l H x * (symbol (r * phase x) : ℂ)‖ ≤ 4 * ‖angular l (H-1)‖ := by
  have hf : angular l H x = (phase x-1) * angular l (H-1) x := by
    cases H with
    | zero => omega
    | succ H => simp only [angular,ContinuousMap.coe_mk,Nat.add_sub_cancel,mult,pow_succ]; ring
  obtain ⟨hp,hu,hd⟩ := radial_distance (norm_phase x) hr hr'
  rw [hf,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,symbol,abs_neg,mul_right_comm]
  apply mul_le_mul _ ((angular l (H-1)).norm_coe_le_norm x) (norm_nonneg _) (by norm_num)
  apply (mul_le_mul_of_nonneg_right hd (abs_nonneg _)).trans
  rw [mul_assoc]
  linarith [log_x_bound hp hu]


lemma left_radius : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 ≤ r ∧ r < 1 := by
  filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds (show (0:ℝ) < 1 by norm_num)).filter_mono
    nhdsWithin_le_nhds] with r hr h0
  exact ⟨h0.le,hr⟩

lemma abel_symbol (l : ℝ) {H : ℕ} (hH : 0 < H) (n : ℤ) :
    Tendsto (fun r : ℝ => fourierCoeff (fun x => angular l H x *
      (symbol (r * phase x) : ℂ)) n) (𝓝[<] 1)
    (𝓝 (fourierCoeff (fun x => angular l H x * (symbol (phase x) : ℂ)) n)) := by
  let F := fun (r : ℝ) (x : Tor) => fourier (-n) x * (angular l H x * (symbol (r*phase x):ℂ))
  let f := fun x : Tor => fourier (-n) x * (angular l H x * (symbol (phase x):ℂ))
  refine tendsto_integral_filter_of_dominated_convergence (μ:=haarAddCircle) (l:=𝓝[<] 1)
    (F:=F) (f:=f) (fun _ => 4 * ‖angular l (H-1)‖) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [left_radius] with r hr
    apply Continuous.aestronglyMeasurable
    have hs : Continuous (fun x : Tor => Real.log ‖1-r*phase x‖) :=
      Continuous.log (by unfold phase; fun_prop)
        (fun x => (radial_distance (norm_phase x) hr.1 hr.2).1.ne')
    unfold F symbol
    fun_prop
  · filter_upwards [left_radius] with r hr
    exact Eventually.of_forall fun x => by
      unfold F
      rw [norm_mul,norm_fourier,one_mul]
      exact bound_angular l hH x hr.1 hr.2
  · refine Eventually.of_forall fun x => ?_
    by_cases hx : phase x = 1
    · have hh : angular l H x = 0 := by change mult _ _ _ = _;rw [hx,at_one]
      simp only [F,f,hh,zero_mul,mul_zero]
      exact tendsto_const_nhds
    · have hs : ContinuousAt (fun r : ℝ => Real.log ‖1-r*phase x‖) 1 := by
        apply ContinuousAt.log (by fun_prop)
        simpa using (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm hx)))
      have hF : ContinuousAt (fun r : ℝ => F r x) 1 := by unfold F symbol;fun_prop
      have hf : F 1 x = f x := by simp [F,f]
      rw [←hf]
      exact hF.continuousWithinAt

lemma coeff_symbol (l : ℝ) {H : ℕ} (hH : 0 < H) (hs : Summable (coeff l H)) (n : ℤ) :
    ∑' j, coeff l H j * (K (n-j) : ℂ) =
    fourierCoeff (fun x => angular l H x * (symbol (phase x) : ℂ)) n := by
  let F := fun (r : ℝ) (j : ℤ) => damp r j * coeff l H (n-j)
  let g := fun j : ℤ => (K j : ℂ) * coeff l H (n-j)
  have ha : Tendsto (fun r => ∑' j, F r j) (𝓝[<] 1) (𝓝 (∑' j, g j)) := by
    refine tendsto_tsum_of_dominated_convergence (bound:=fun j => ‖coeff l H (n-j)‖)
      ((Equiv.subLeft n).summable_iff.mpr hs.norm) ?_ ?_
    · intro j
      have hc : Continuous (fun r => F r j) := by unfold F damp;fun_prop
      have he : F 1 j = g j := by simp [F,g,damp]
      rw [←he]
      exact hc.continuousAt.continuousWithinAt
    · filter_upwards [left_radius] with r hr j
      unfold F
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _)
        ((damp_bound hr.1 j).trans (pow_le_one₀ hr.1 hr.2.le))
  have he : ∑' j, g j = ∑' j, coeff l H j * (K (n-j) : ℂ) := by
    rw [← (Equiv.subLeft n).tsum_eq g]
    exact tsum_congr fun j => by simp [g,mul_comm]
  rw [←he]
  exact tendsto_nhds_unique ha ((abel_symbol l hH n).congr'
    (left_radius.mono fun r hr => (sum_damp l H n hr.1 hr.2).symm))

end Trinomial.LogMultiplier
