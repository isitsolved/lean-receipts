module
public import Localisation_I_Current_v001
/-!
# One event for Euclidean position and every speed
-/
@[expose] public section
noncomputable section
namespace Ballistic
open MeasureTheory Filter Set
open scoped Topology lp ENNReal ComplexInnerProductSpace
variable {ι J Ω : Type*} [Fintype J] {F : Flow (Space ι) K}

def radius (X : J → ι → ℝ) (i : ι) := √(∑ j, (X j i)^2)

theorem hasSquares (x : Space ι) :
    HasSum (fun i => ‖x i‖^2) (‖x‖^2) := by
  simpa using lp.hasSum_norm (by norm_num) x

theorem memSquares {f : ι → ℂ} : Memℓp f 2 ↔ Summable (fun i => ‖f i‖^2) := by
  simpa using (memℓp_gen_iff (f := f) (p := 2) (by norm_num))

variable {X : J → ι → ℝ}
theorem radiusDom {x : Space ι} (h : ∀ j, x ∈ dom (X j)) :
    x ∈ dom (radius X) ∧ ‖diag (radius X) x‖^2 = ∑ j, ‖diag (X j) x‖^2 := by
  let f := fun i => (radius X i : ℂ) * x i
  have hs : HasSum (fun i => ‖f i‖^2) (∑ j, ‖diag (X j) x‖^2) := by
    have hh := hasSum_sum (s := Finset.univ) (f := fun j i => ‖diag (X j) x i‖^2)
      (a := fun j => ‖diag (X j) x‖^2) (fun _ _ => hasSquares _)
    convert hh using 1
    funext i
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs,radius,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [diag_apply (h j),norm_mul,mul_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  let y : Space ι := ⟨f,memSquares.mpr hs.summable⟩
  have hx : x ∈ dom (radius X) := ⟨y,fun _ => rfl⟩
  have eq : diag (radius X) x = y := lp.ext (funext fun i => diag_apply hx i)
  refine ⟨hx,?_⟩
  rw [eq]; exact (hasSquares y).unique hs

theorem coordDom {x : Space ι} (h : x ∈ dom (radius X)) (j : J) : x ∈ dom (X j) := by
  have bd : ∀ i, ‖(X j i : ℂ) * x i‖ ≤ ‖diag (radius X) x i‖ := by
    intro i
    rw [diag_apply h,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
      Real.norm_eq_abs,Real.norm_eq_abs,radius,abs_of_nonneg (Real.sqrt_nonneg _)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k => (X k i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
  exact ⟨⟨_,(lp.memℓp _).mono' bd⟩,fun _ => rfl⟩

def m2 (X : J → ι → ℝ) (F : Flow (Space ι) K) (x : Space ι) (t : ℝ) :=
  ‖diag (radius X) (F.U t x)‖^2

theorem splitM2 {x : Space ι} (inv : ∀ j, ∀ y ∈ dom (X j), ∀ t, F.U t y ∈ dom (X j))
    (hx : x ∈ dom (radius X)) (t : ℝ) :
    m2 X F x t / t^2 = ∑ j, (‖diag (X j) (F.U t x)‖ / |t|)^2 := by
  rw [m2,(radiusDom fun j => inv j x (coordDom hx j) t).2,Finset.sum_div]
  simp only [div_pow,sq_abs]

def outside (X : J → ι → ℝ) (R : ℝ) (x : Space ι) : Space ι :=
  ⟨fun i => if R < radius X i then x i else 0, (lp.memℓp x).mono' fun i => by
    split <;> simp⟩

theorem outside_eq {t : ℝ} (ht : t ≠ 0) (v : ℝ) (x : Space ι) :
    outside X (v*|t|) x = tail (radius X) v t x := by
  apply lp.ext; funext i
  change (if v*|t| < radius X i then x i else 0) =
    (if v < |radius X i / t| then x i else 0)
  have nn : 0 ≤ radius X i := Real.sqrt_nonneg _
  simp only [abs_div,abs_of_nonneg nn,lt_div_iff₀ (abs_pos.mpr ht)]

theorem eventually_ne_zero : ∀ᶠ t in both, t ≠ 0 := eventually_sup.mpr
  ⟨(eventually_gt_atTop _).mono fun _ ht => ht.ne',
   (eventually_lt_atBot _).mono fun _ ht => ht.ne⟩

def Radial (X : J → ι → ℝ) (F : Flow (Space ι) K) : Prop :=
  (∀ x ∈ dom (radius X), (∀ t, F.U t x ∈ dom (radius X)) ∧
    Tendsto (fun t => m2 X F x t / t^2) both (𝓝 0)) ∧
  ∀ x (v : ℝ), 0 < v → Tendsto (fun t => ‖outside X (v*|t|) (F.U t x)‖^2) both (𝓝 0)

variable [DecidableEq ι]
theorem radialOfCoords (inv : ∀ j, ∀ y ∈ dom (X j), ∀ t, F.U t y ∈ dom (X j))
    (zero : ∀ j, ZeroTransport (X j) F) : Radial X F := by
  have hi : ∀ x ∈ dom (radius X), ∀ t, F.U t x ∈ dom (radius X) :=
    fun x hx t => (radiusDom fun j => inv j x (coordDom hx j) t).1
  have hm : ∀ x ∈ dom (radius X), Tendsto (fun t => m2 X F x t / t^2) both (𝓝 0) := by
    intro x hx
    simp only [splitM2 inv hx]
    have h := tendsto_finsetSum Finset.univ (fun j _ =>
      ((zero j).2.1 x (coordDom hx j)).pow 2)
    simpa using h
  refine ⟨fun x hx => ⟨hi x hx,hm x hx⟩,?_⟩
  let A : Velocity F := ⟨0,by simp, by
    intro x; apply lp.ext; funext i; simp,by simp⟩
  have h : Tracks (radius X) A both := by
    refine ⟨hi, fun x hx => ?_⟩
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have z := (hm x hx).sqrt
    simp only [m2,Real.sqrt_zero, ← div_pow, Real.sqrt_sq_eq_abs] at z
    change Tendsto (fun t => ‖scaled (radius X) t (F.U t x) - F.U t 0‖) both (𝓝 0)
    simp only [map_zero,sub_zero,scaled,norm_smul,
      Real.norm_eq_abs,abs_inv,inv_mul_eq_div]
    simpa only [abs_div,abs_norm] using z
  intro x v hv
  have h' := (h.exterior hv (by change ‖(0 : Op ι)‖ ≤ _; rw [norm_zero]; positivity) x).norm.pow 2
  simp only [norm_zero,zero_pow (by decide : 2 ≠ 0)] at h'
  apply h'.congr'
  filter_upwards [eventually_ne_zero] with t ht
  rw [outside_eq ht]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U : Ω → Flow (Space ι) K} {A : J → Ω → ℝ → Op ι} {B : J → ℝ}

omit [DecidableEq ι] in
theorem m2Bound {C : J → ℝ → Op ι}
    (p : ∀ j, PositionIdentity (X j) F (C j))
    (bd : ∀ j t, ‖C j t‖ ≤ B j)
    {x : Space ι} (hx : x ∈ dom (radius X)) {t : ℝ} (ht : 1 ≤ |t|) :
    ‖m2 X F x t / t^2‖ ≤ ∑ j, (‖diag (X j) x‖ + B j * ‖x‖)^2 := by
  have hn : t ≠ 0 := abs_pos.mp (lt_of_lt_of_le zero_lt_one ht)
  rw [Real.norm_eq_abs,splitM2 (fun j => (p j).inv) hx,
    abs_of_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
  apply Finset.sum_le_sum
  intro j _
  apply pow_le_pow_left₀ (by positivity)
  have hu := norm_add_le (t⁻¹ • diag (X j) x) (C j t x)
  rw [← (p j).eq x (coordDom hx j) t hn,pull,F.norm,scaled,norm_smul,norm_smul,
    Real.norm_eq_abs,abs_inv,inv_mul_eq_div,inv_mul_eq_div] at hu
  exact hu.trans (add_le_add (div_le_self (norm_nonneg _) ht)
    ((C j t).le_of_opNorm_le (bd j t) x))

omit [DecidableEq ι] in
theorem meanM2 [Countable ι]
    (meas : ∀ t x i, Measurable (fun ω => (U ω).U t x i))
    (good : ∀ᵐ ω ∂P, Radial X (U ω) ∧
        (∀ j, PositionIdentity (X j) (U ω) (A j ω)) ∧
        ∀ j t, ‖A j ω t‖ ≤ B j)
    {x : Space ι} (hx : x ∈ dom (radius X)) :
    Tendsto (fun t => (∫ ω, m2 X (U ω) x t ∂P) / t^2) both (𝓝 0) := by
  let b := ∑ j, (‖diag (X j) x‖ + B j * ‖x‖)^2
  let g := fun t ω => m2 X (U ω) x t / t^2
  have hm : ∀ t, AEStronglyMeasurable (g t) P := by
    intro t
    have h : Measurable (fun ω => ∑' i, ‖(radius X i : ℂ) * (U ω).U t x i‖^2) :=
      Measurable.tsum fun i => ((meas t x i).const_mul _).norm.pow_const 2
    apply (h.div_const (t^2)).aestronglyMeasurable.congr
    filter_upwards [good] with ω hω
    have hy := (hω.1.1 x hx).1 t
    simp only [g,m2,← (hasSquares (diag (radius X) ((U ω).U t x))).tsum_eq,
      diag_apply hy]
  have hev : ∀ᶠ t in both, 1 ≤ |t| := by
    refine eventually_sup.mpr ⟨(eventually_ge_atTop 1).mono fun t ht => ht.trans (le_abs_self _),
      (eventually_le_atBot (-1)).mono fun t ht => ?_⟩
    exact (show 1 ≤ -t by linarith).trans (neg_le_abs t)
  have bound : ∀ᶠ t in both, ∀ᵐ ω ∂P, ‖g t ω‖ ≤ b :=
    hev.mono fun t ht => good.mono fun ω h => m2Bound h.2.1 h.2.2 hx ht
  have lim : ∀ᵐ ω ∂P, Tendsto (fun t => g t ω) both (𝓝 0) :=
    good.mono fun ω h => (h.1.1 x hx).2
  have z := tendsto_integral_filter_of_dominated_convergence
    (F := g) (f := fun _ => 0) (fun _ => b) (Eventually.of_forall hm)
    bound (integrable_const _) lim
  simpa only [g,integral_div,integral_zero] using z

#print axioms radialOfCoords
#print axioms meanM2
end Ballistic
