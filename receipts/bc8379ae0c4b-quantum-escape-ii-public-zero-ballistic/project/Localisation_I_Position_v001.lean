module
public import Localisation_I_Model_v001
/-!
# Scaled positions, sharp cutoffs and vector convergence
A geometric iteration on exterior norms replaces continuous functional calculus.
-/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set
open scoped lp Topology ComplexConjugate ComplexInnerProductSpace

section Dense
variable {E : Type*} [NormedAddCommGroup E] {α : Type*} {l : Filter α}

theorem extendBound {D : Set E} (hd : Dense D) {g : α → E → E} {B C : ℝ}
    (hb : 0 ≤ B) (hc : 0 ≤ C)
    (lip : ∀ n x y, ‖g n x - g n y‖ ≤ C * ‖x-y‖)
    (ok : ∀ x ∈ D, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in l, ‖g n x‖ < B*‖x‖ + ε)
    (x : E) (ε : ℝ) (he : 0 < ε) : ∀ᶠ n in l, ‖g n x‖ < B*‖x‖ + ε := by
  have hp : 0 < C+B+1 := by positivity
  obtain ⟨y,hy,hxy⟩ := hd.exists_dist_lt x (div_pos (half_pos he) hp)
  rw [dist_eq_norm,lt_div_iff₀ hp] at hxy
  have a := mul_le_mul_of_nonneg_left (norm_sub_norm_le y x) hb
  rw [norm_sub_rev y x] at a
  filter_upwards [ok y hy (ε/2) (half_pos he)] with n hn
  linarith [lip n x y, norm_sub_norm_le (g n x) (g n y),norm_nonneg (x-y)]

theorem extendZero {D : Set E} (hd : Dense D) {g : α → E → E} {C : ℝ}
    (hc : 0 ≤ C) (lip : ∀ n x y, ‖g n x - g n y‖ ≤ C * ‖x-y‖)
    (ok : ∀ x ∈ D, Tendsto (fun n => g n x) l (𝓝 0))
    (x : E) : Tendsto (fun n => g n x) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  simp only [dist_zero_right]
  simpa only [zero_mul, zero_add] using extendBound hd (le_refl (0:ℝ)) hc lip
    (l := l) (fun y hy δ hδ => by
      simpa only [dist_zero_right,zero_mul,zero_add] using
        Metric.tendsto_nhds.mp (ok y hy) δ hδ) x ε he

theorem vanish {g : α → E → E} {D : Set E} (hd : Dense D)
    {V : E → E} {M : ℝ} (hm : 0 < M) (hv : ∀ x, ‖V x‖ ≤ (M/2)*‖x‖)
    (lip : ∀ n x y, ‖g n x - g n y‖ ≤ 1 * ‖x-y‖)
    (hn : ∀ n x, ‖g n x‖ ≤ ‖x‖)
    (step : ∀ x ∈ D, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, M*‖g n x‖ < ‖g n (V x)‖ + ε) (x : E) :
    Tendsto (fun n => g n x) l (𝓝 0) := by
  have h : ∀ k : ℕ, ∀ y, ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in l, ‖g n y‖ < (1/2:ℝ)^k * ‖y‖ + ε := by
    intro k
    induction k with
    | zero =>
      intro y ε he; filter_upwards with n; simpa using (hn n y).trans_lt (lt_add_of_pos_right _ he)
    | succ k ih =>
      apply extendBound hd (by positivity) zero_le_one lip
      intro y hy ε he
      have hd' : 0 < M*ε/2 := by positivity
      filter_upwards [ih (V y) _ hd', step y hy _ hd'] with n hn' hs
      apply lt_of_mul_lt_mul_left _ hm.le
      rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left (hv y) (show 0 ≤ (1/2:ℝ)^k by positivity)]
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_const ‖x‖
  rw [zero_mul] at z
  obtain ⟨k,hk⟩ := (z.eventually (gt_mem_nhds (half_pos he))).exists
  filter_upwards [h k x _ (half_pos he)] with n hn'
  rw [dist_zero_right]; exact hn'.trans (by simpa using add_lt_add_left hk (ε/2))
end Dense

variable {ι : Type*}
def scaled (X : ι → ℝ) (t : ℝ) (x : Space ι) := (t⁻¹ : ℝ) • diag X x
theorem scaled_apply {X : ι → ℝ} (t : ℝ) {x : Space ι} (h : x ∈ dom X) (i : ι) :
    scaled X t x i = ((X i / t : ℝ) : ℂ) * x i := by
  simp only [scaled,FunLike.coe_smul, Pi.smul_apply,diag_apply h,Complex.real_smul,
    Complex.ofReal_div, Complex.ofReal_inv]
  ring

def tail (X : ι → ℝ) (M t : ℝ) (x : Space ι) : Space ι :=
  ⟨fun i => if M < |X i / t| then x i else 0, (lp.memℓp x).mono' fun i => by
    split <;> simp⟩

def clip (X : ι → ℝ) (M t : ℝ) (x : Space ι) : Space ι :=
  ⟨fun i => if M < |X i / t| then 0 else ((X i / t : ℝ) : ℂ) * x i,
    ((lp.memℓp x).norm.const_mul |M|).mono fun i => by
      split
      · simp; positivity
      · rename_i h
        rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right ((le_of_not_gt h).trans (le_abs_self _)) (norm_nonneg _)⟩

variable (X : ι → ℝ) {M : ℝ}
theorem tail_le (M t : ℝ) (x : Space ι) : ‖tail X M t x‖ ≤ ‖x‖ := by
  apply lp.norm_mono (by simp)
  intro i; unfold tail; dsimp; split <;> simp

theorem tail_lip (M t : ℝ) (x y : Space ι) :
    ‖tail X M t x - tail X M t y‖ ≤ ‖x-y‖ := by
  apply lp.norm_mono (by simp)
  intro i; simp only [tail,FunLike.coe_sub,Pi.sub_apply]; dsimp; split <;> simp

theorem clip_lip (hm : 0 ≤ M) (t : ℝ) (x y : Space ι) :
    ‖clip X M t x - clip X M t y‖ ≤ M * ‖x-y‖ := by
  rw [← abs_of_nonneg hm,← Real.norm_eq_abs,← norm_smul]
  apply lp.norm_mono (by simp)
  intro i; simp only [clip,FunLike.coe_sub,Pi.sub_apply,FunLike.coe_smul,Pi.smul_apply,norm_smul,
    Real.norm_eq_abs,abs_of_nonneg hm]
  dsimp
  split
  · simp; positivity
  · rename_i h
    rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (le_of_not_gt h) (norm_nonneg _)

theorem tail_scaled (hm : 0 ≤ M) (t : ℝ) {x : Space ι} (hx : x ∈ dom X) :
    M * ‖tail X M t x‖ ≤ ‖tail X M t (scaled X t x)‖ := by
  conv_lhs => lhs; rw [← abs_of_nonneg hm,← Real.norm_eq_abs]
  rw [← norm_smul]
  apply lp.norm_mono (by simp)
  intro i; simp only [tail,FunLike.coe_smul,Pi.smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg hm,scaled_apply t hx]
  dsimp
  split
  · rename_i h
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right h.le (norm_nonneg _)
  · simp

theorem clipped (M t : ℝ) {x : Space ι} (hx : x ∈ dom X) :
    clip X M t x = scaled X t x - tail X M t (scaled X t x) := by
  apply lp.ext; funext i
  simp only [clip,tail,FunLike.coe_sub,Pi.sub_apply,scaled_apply t hx]
  dsimp
  split <;> simp

variable {X} {F : Flow (Space ι) K} {A : Velocity F} {l : Filter ℝ}

/-- Scaled position approximates the transported velocity only on the position domain. -/
structure Tracks (X : ι → ℝ) {F : Flow (Space ι) K} (A : Velocity F) (l : Filter ℝ) : Prop where
  inv : ∀ x ∈ dom X, ∀ t, F.U t x ∈ dom X
  approx : ∀ x ∈ dom X, Tendsto (fun t => scaled X t (F.U t x) - F.U t (A.V x)) l (𝓝 0)

variable [DecidableEq ι]

theorem Tracks.exterior (h : Tracks X A l) (hm : 0 < M) (hv : ‖A.V‖ ≤ M/2)
    (x : Space ι) : Tendsto (fun t => tail X M t (F.U t x)) l (𝓝 0) := by
  refine vanish (g := fun t u => tail X M t (F.U t u)) (domDense X) hm
    (A.V.le_of_opNorm_le hv) ?_ ?_ ?_ x
  · intro t u v
    simpa only [one_mul,← map_sub,F.norm] using tail_lip X M t (F.U t u) (F.U t v)
  · intro t u; exact (tail_le X M t _).trans_eq (F.norm t u)
  · intro u hu ε he
    filter_upwards [Metric.tendsto_nhds.mp (h.approx u hu) ε he] with t ht
    rw [dist_zero_right] at ht
    have a := tail_scaled X hm.le t (h.inv u hu t)
    have b := tail_lip X M t (scaled X t (F.U t u)) (F.U t (A.V u))
    linarith [norm_sub_norm_le (tail X M t (scaled X t (F.U t u)))
      (tail X M t (F.U t (A.V u)))]

theorem Tracks.readout (h : Tracks X A l) (hm : 0 < M) (hv : ‖A.V‖ ≤ M/2)
    (x : Space ι) :
    Tendsto (fun t => clip X M t (F.U t x) - F.U t (A.V x)) l (𝓝 0) := by
  refine extendZero (g := fun t u => clip X M t (F.U t u) - F.U t (A.V u))
    (domDense X) (show 0 ≤ M + M/2 by positivity) ?_ ?_ x
  · intro t u v
    rw [sub_sub_sub_comm,add_mul,← map_sub,← map_sub]
    apply norm_sub_le_of_le
    · simpa only [← map_sub,F.norm] using clip_lip X hm.le t (F.U t u) (F.U t v)
    · rw [F.norm]; exact A.V.le_of_opNorm_le hv _
  · intro u hu
    have hz : Tendsto (fun t => tail X M t (scaled X t (F.U t u)) -
        tail X M t (F.U t (A.V u))) l (𝓝 0) :=
      squeeze_zero_norm (fun t => tail_lip X M t _ _)
        (tendsto_zero_iff_norm_tendsto_zero.mp (h.approx u hu))
    have hw := hz.add (h.exterior hm hv (A.V u))
    simp only [sub_add_cancel,add_zero] at hw
    have hh := (h.approx u hu).sub hw
    rw [sub_zero] at hh
    apply hh.congr; intro t; rw [clipped X M t (h.inv u hu t),sub_right_comm]

theorem Tracks.seen (h : Tracks X A l) (hm : 0 < M) (hv : ‖A.V‖ ≤ M/2)
    {p : ℕ → ℝ} (hp : Tendsto p atTop l) : Seen A (clip X M) p :=
  fun x => (h.readout hm hv x).comp hp

#print axioms Tracks.seen
end Ballistic
