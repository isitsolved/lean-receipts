module
public import Localisation_I_Lift_v001
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Normed.Group.Tannery

/-! Exact diagonal dynamics. No boundedness or moment assumption on the potential. -/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp
variable {ι α : Type*}

theorem squareLimit {l : Filter α} {u : α → Space ι} {x : Space ι}
    (pt : ∀ i, Tendsto (fun a => u a i) l (𝓝 (x i)))
    {b : ι → ℝ} (hs : Summable (fun i => b i ^ 2))
    (bd : ∀ᶠ a in l, ∀ i, ‖u a i - x i‖ ≤ b i) : Tendsto u l (𝓝 x) := by
  have h : Tendsto (fun a => ∑' i, ‖u a i - x i‖^2) l (𝓝 (∑' _ : ι, (0:ℝ))) := by
    apply tendsto_tsum_of_dominated_convergence hs
    · intro i; simpa using ((pt i).sub_const (x i)).norm.pow 2
    · filter_upwards [bd] with a ha i
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (ha i) 2
  have eq : ∀ a, ∑' i, ‖u a i - x i‖^2 = ‖u a - x‖^2 := fun a => (hasSquares (u a-x)).tsum_eq
  simp only [eq,tsum_zero] at h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_sq_eq_abs,abs_norm,Real.sqrt_zero] using h.sqrt

def phase (r t : ℝ) := Complex.exp ((t:ℂ) * (-Complex.I * (r:ℂ)))

@[simp] theorem phase_abs (r t : ℝ) : ‖phase r t‖ = 1 := by
  rw [phase,show (t:ℂ)*(-Complex.I*r) = ((-(t*r):ℝ):ℂ)*Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _
@[simp] theorem phase_zero (r : ℝ) : phase r 0 = 1 := by simp [phase]
theorem phase_d (r t : ℝ) : HasDerivAt (phase r) (phase r t * (-Complex.I*r)) t := by
  unfold phase; simpa only [Complex.ofReal_one,one_mul] using (((hasDerivAt_id' t).ofReal_comp.mul_const (-Complex.I*r)).cexp)

def rotate (q : ι → ℝ) (t : ℝ) (x : Space ι) : Space ι :=
  ⟨fun i => phase (q i) t * x i,(lp.memℓp x).mono' fun i => by simp⟩

theorem rotate_ip (q : ι → ℝ) (t : ℝ) (x y : Space ι) :
    ⟪rotate q t x,rotate q t y⟫ = ⟪x,y⟫ := by
  rw [lp.inner_eq_tsum,lp.inner_eq_tsum]
  apply tsum_congr; intro i
  change phase (q i) t * y i * conj (phase (q i) t * x i) = y i * conj (x i)
  have eq : phase (q i) t * conj (phase (q i) t) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,phase_abs]; simp
  rw [map_mul,mul_mul_mul_comm,eq,one_mul]

def R (q : ι → ℝ) (t : ℝ) : Op ι :=
  LinearMap.mkContinuous (𝕜 := ℂ)
    { toFun := rotate q t
      map_add' := fun x y => lp.ext (funext fun i => mul_add _ _ _)
      map_smul' := fun c x => lp.ext (funext fun i => mul_left_comm _ _ _) } 1
    (by
      intro x
      change ‖rotate q t x‖ ≤ 1*‖x‖
      rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),rotate_ip,← norm_eq_sqrt_re_inner,one_mul])

theorem R_at (q : ι → ℝ) (t : ℝ) (x : Space ι) (i : ι) :
    R q t x i = phase (q i) t * x i := rfl
theorem R_ip (q : ι → ℝ) (t : ℝ) (x y : Space ι) :
    ⟪R q t x,R q t y⟫ = ⟪x,y⟫ := rotate_ip _ _ _ _
@[simp] theorem R_norm (q : ι → ℝ) (t : ℝ) (x : Space ι) : ‖R q t x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),R_ip,← norm_eq_sqrt_re_inner]
@[simp] theorem R_zero (q : ι → ℝ) (x : Space ι) : R q 0 x = x := by
  apply lp.ext; funext i; simp [R_at]
theorem R_add (q : ι → ℝ) (t s : ℝ) (x : Space ι) : R q t (R q s x) = R q (t+s) x := by
  apply lp.ext; funext i; simp only [R_at,phase,Complex.ofReal_add,add_mul,Complex.exp_add,mul_assoc]

theorem R_lim {l : Filter α} {Q : α → ι → ℝ} {T : α → ℝ} {u : α → Space ι}
    {q : ι → ℝ} {t : ℝ} {x : Space ι} (hq : Tendsto Q l (𝓝 q)) (ht : Tendsto T l (𝓝 t))
    (hx : Tendsto u l (𝓝 x)) : Tendsto (fun a => R (Q a) (T a) (u a)) l (𝓝 (R q t x)) := by
  have h : Tendsto (fun a => R (Q a) (T a) x) l (𝓝 (R q t x)) := by
    apply squareLimit (b := fun i => 2*‖x i‖)
    · intro i
      simp only [R_at,phase]
      have hi := tendsto_pi_nhds.mp hq i
      exact (Complex.continuous_exp.continuousAt.tendsto.comp ((Complex.continuous_ofReal.continuousAt.tendsto.comp ht).mul ((Complex.continuous_ofReal.continuousAt.tendsto.comp hi).const_mul (-Complex.I)))).mul_const _
    · simp only [mul_pow]; exact (hasSquares x).summable.mul_left _
    · filter_upwards with a i
      apply (norm_sub_le _ _).trans
      simp [R_at,two_mul]
  have e : Tendsto (fun a => R (Q a) (T a) (u a) - R (Q a) (T a) x) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [← map_sub,R_norm]
    exact tendsto_iff_norm_sub_tendsto_zero.mp hx
  simpa using e.add h

theorem R_cont [TopologicalSpace α] {Q : α → ι → ℝ} {T : α → ℝ} {u : α → Space ι}
    (hq : Continuous Q) (ht : Continuous T) (hx : Continuous u) :
    Continuous (fun a => R (Q a) (T a) (u a)) :=
  continuous_iff_continuousAt.mpr fun _ => R_lim hq.continuousAt ht.continuousAt hx.continuousAt

theorem phase_diff (r t : ℝ) : ‖phase r t - 1‖ ≤ |r| * |t| := by
  simpa using (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := phase r) (f' := fun s => phase r s * (-Complex.I*r)) (C := |r|)
    (fun s _ => (phase_d r s).hasDerivWithinAt) (fun s _ => by simp)
    (mem_univ (0:ℝ)) (mem_univ t)

theorem R_deriv {q : ι → ℝ} {x : Space ι} (hx : x ∈ dom q) :
    HasDerivAt (fun t => R q t x) (-Complex.I • diag q x) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,R_zero]
  apply squareLimit (b := fun i => 2*‖diag q x i‖)
  · intro i
    have d := ((phase_d (q i) 0).mul_const (x i))
    simpa only [R_at,FunLike.coe_smul,FunLike.coe_sub,Pi.smul_apply,Pi.sub_apply,
      smul_eq_mul,diag_apply hx,phase_zero,one_mul,mul_assoc,zero_add] using
      (hasDerivAt_iff_tendsto_slope_zero.mp d)
  · simp only [mul_pow]; exact (hasSquares (diag q x)).summable.mul_left _
  · filter_upwards [self_mem_nhdsWithin] with t ht i
    have ht' : t ≠ 0 := ht
    rw [two_mul]
    apply norm_sub_le_of_le
    · simp only [FunLike.coe_smul,Pi.smul_apply,FunLike.coe_sub,Pi.sub_apply,R_at,norm_smul,
        Real.norm_eq_abs,abs_inv,diag_apply hx,← sub_one_mul,norm_mul,Complex.norm_real]
      rw [inv_mul_le_iff₀ (abs_pos.mpr ht')]
      exact (mul_le_mul_of_nonneg_right (phase_diff _ _) (norm_nonneg _)).trans_eq (by ring)
    · simp

#print axioms R_deriv
end Ballistic
