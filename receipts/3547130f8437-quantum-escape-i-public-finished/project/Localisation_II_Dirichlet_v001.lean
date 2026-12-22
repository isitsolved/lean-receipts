import Localisation_II_Continuum_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

/-!
# The normalised Dirichlet kernel

The solution is the locally uniform limit of the iterates. The proof gives
existence, uniqueness on the half-line, and continuity in energy of each
compactly supported test transform.
-/
namespace LocalisationII

variable {U : ℝ → ℝ} {M x R : ℝ}

def kernel (U : ℝ → ℝ) (E x : ℝ) : ℂ :=
  ∑' n : ℕ, (pic U (n+1) E x - pic U n E x)

private theorem pic_step (hU : Potential U M) (E : ℝ) (n : ℕ) (hx : 0 ≤ x) :
    ‖pic U (n+1) E x - pic U n E x‖ ≤ (1/2:ℝ)^n * Real.exp (rate (M+(|E|+1))*x) := by
  let A := M+(|E|+1)
  have hA : 0 < A := add_pos_of_nonneg_of_pos hU.nonneg (by positivity)
  induction n generalizing x with
  | zero =>
    simp only [pic, vol, mul_zero, integral_zero, add_zero, sub_zero, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hx, pow_zero, one_mul]
    apply (show x ≤ Real.exp x by linarith [Real.add_one_le_exp x]).trans
    rw [Real.exp_le_exp, rate, add_mul, one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (by norm_num) hA.le) hx)
  | succ n ih =>
    change ‖((x:ℂ) + vol U E (pic U (n+1) E) x) - ((x:ℂ) + vol U E (pic U n E) x)‖ ≤ _
    rw [add_sub_add_left_eq_sub,
      vol_sub hU E (pic_cont hU (n+1) E x) (pic_cont hU n E x),
      show (1/2:ℝ)^(n+1) = (1/2:ℝ)^n/2 by rw [pow_succ]; ring]
    apply vol_half hA (by positivity) hx _ (fun y hy => ih hy.1)
    exact fun y hy => (abs_sub _ _).trans
      (add_le_add (hU.bounded y hy.1) (le_add_of_nonneg_right zero_le_one))

theorem pic_converges (hU : Potential U M) (E R : ℝ) :
    TendstoUniformlyOn (fun n => pic U n E) (kernel U E) atTop (Icc 0 R) := by
  let c := rate (M+(|E|+1))
  have hc : 0 ≤ c := by
    have := hU.nonneg
    unfold c rate
    positivity
  let F := fun (n : ℕ) (x : ℝ) => pic U (n+1) E x - pic U n E x
  have hF : ∀ n : ℕ, ∀ x ∈ Icc 0 R, ‖F n x‖ ≤ (1/2:ℝ)^n * Real.exp (c*R) :=
    fun n x hx => (pic_step hU E n hx.1).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hx.2 hc)) (by positivity))
  have hu := tendstoUniformlyOn_tsum_nat
    ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right
      (Real.exp (c*R))) hF
  have he : (fun N x => ∑ n ∈ Finset.range N, F n x) = fun n x => pic U n E x := by
    funext n x
    exact (Finset.sum_range_sub (fun j => pic U j E x) n).trans (sub_zero _)
  rw [he] at hu
  exact hu

theorem kernel_cont (hU : Potential U M) (E R : ℝ) :
    ContinuousOn (kernel U E) (Icc 0 R) :=
  (pic_converges hU E R).continuousOn (Frequently.of_forall fun n => pic_cont hU n E R)

private theorem vol_converges (hU : Potential U M) (E : ℝ) (hx : 0 ≤ x) :
    Tendsto (fun n => vol U E (pic U n E) x) atTop (𝓝 (vol U E (kernel U E) x)) := by
  let A := M+(|E|+1)
  have hA : 0 < A := add_pos_of_nonneg_of_pos hU.nonneg (by positivity)
  have hc : 0 ≤ rate A := by unfold rate; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let d := ε / Real.exp (rate A*x)
  have hd : 0 < d := by unfold d; positivity
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (pic_converges hU E x) d hd] with n hn
  rw [dist_comm, dist_eq_norm, vol_sub hU E (kernel_cont hU E x) (pic_cont hU n E x)]
  apply lt_of_le_of_lt (vol_half hA hd.le hx ?_ ?_)
  · have he : d * Real.exp (rate A*x) = ε := div_mul_cancel₀ ε (Real.exp_pos _).ne'
    linarith
  · exact fun y hy => (abs_sub _ _).trans
      (add_le_add (hU.bounded y hy.1) (le_add_of_nonneg_right zero_le_one))
  · intro y hy
    have hh := hn y hy
    rw [dist_eq_norm] at hh
    exact hh.le.trans (le_mul_of_one_le_right hd.le
      (Real.one_le_exp_iff.mpr (mul_nonneg hc hy.1)))

theorem kernel_dirichlet (hU : Potential U M) : Dirichlet U (kernel U) where
  cont := kernel_cont hU
  eqn := by
    intro E x hx
    have hc := (pic_converges hU E x).tendsto_at (show x ∈ Icc 0 x from ⟨hx, le_rfl⟩)
    apply tendsto_nhds_unique (hc.comp (tendsto_add_atTop_nat 1))
    exact (vol_converges hU E hx).const_add (x:ℂ)

theorem kernel_unique (hU : Potential U M) {s : ℝ → ℝ → ℂ} (hs : Dirichlet U s)
    (E : ℝ) (hx : 0 ≤ x) : s E x = kernel U E x := by
  have hu := (pic_converges hU E x).tendsto_at (show x ∈ Icc 0 x from ⟨hx, le_rfl⟩)
  refine tendsto_nhds_unique ?_ hu
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hlim := ((tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2).mul_const
    (Real.exp (rate (M+(|E|+1))*x))
  rw [mul_zero, zero_mul] at hlim
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => norm_nonneg _)
  intro n
  dsimp only
  rw [norm_sub_rev]
  exact pic_error hU hs (by positivity : 0 < |E|+1) (by linarith) n hx

theorem endpoint_continuous (hU : Potential U M) {s : ℝ → ℝ → ℂ} (hs : Dirichlet U s)
    {v : ℝ → ℂ} (hv : UnitSegment R v) (hR : 0 ≤ R) : Continuous (endpoint s R v) := by
  apply continuous_iff_continuousAt.mpr
  intro E
  let B := |E| + 1
  have hB : 0 < B := by unfold B; positivity
  choose p _ hp using fun n => integrated_pic_poly hU hv n
  have hu : TendstoUniformlyOn (fun n => val (p n)) (endpoint s R v) atTop (Icc (-B) B) := by
    have ht := ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).const_mul 2).mul_const
      (Real.exp ((rate (M+B)+1)*R))
    rw [mul_zero, zero_mul] at ht
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [ht.eventually (gt_mem_nhds hε)] with n hn
    intro y hy
    rw [dist_eq_norm, ← hp n]
    exact lt_of_le_of_lt (endpoint_error hU hs hv hR hB (abs_le.mpr hy) n) hn
  apply (hu.continuousOn (Frequently.of_forall fun n => (val_cont (p n)).continuousOn)).continuousAt
  apply Icc_mem_nhds <;> unfold B <;> linarith [le_abs_self E, neg_le_abs E]

end LocalisationII
