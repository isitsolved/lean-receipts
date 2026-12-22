module
public import Localisation_I_Phase_v001
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Whole-line strong solutions in the interaction picture, by factorial estimates. -/
@[expose] public section
noncomputable section
namespace Ballistic
open Filter Set MeasureTheory
open scoped Topology ComplexConjugate ComplexInnerProductSpace lp
variable {ι : Type*}

def fieldOp (L : Op ι) (q : ι → ℝ) (t : ℝ) : Op ι :=
  -Complex.I • ((R q (-t)).comp (L.comp (R q t)))

theorem field_at (L : Op ι) (q : ι → ℝ) (t : ℝ) (x : Space ι) :
    fieldOp L q t x = -Complex.I • R q (-t) (L (R q t x)) := rfl

theorem field_bound (L : Op ι) (q : ι → ℝ) (t : ℝ) (x : Space ι) :
    ‖fieldOp L q t x‖ ≤ ‖L‖ * ‖x‖ := by
  rw [field_at,norm_smul,norm_neg,Complex.norm_I,one_mul,R_norm]
  exact (L.le_opNorm _).trans_eq (by rw [R_norm])

theorem field_c {α : Type*} [TopologicalSpace α] (L : Op ι) {Q : α → ι → ℝ}
    {T : α → ℝ} {u : α → Space ι} (hq : Continuous Q) (ht : Continuous T) (hx : Continuous u) :
    Continuous (fun a => fieldOp L (Q a) (T a) (u a)) := by
  simp only [field_at]
  exact (R_cont hq ht.neg (L.continuous.comp (R_cont hq ht hx))).const_smul (-Complex.I)

def term (L : Op ι) (x : Space ι) : ℕ → (ι → ℝ) → ℝ → Space ι
  | 0, _, _ => x
  | n+1, q, t => ∫ s in (0:ℝ)..t, fieldOp L q s (term L x n q s)

variable (L : Op ι) (x : Space ι) (q : ι → ℝ)

theorem term_c (n : ℕ) : Continuous (fun p : (ι → ℝ) × ℝ => term L x n p.1 p.2) := by
  induction n with
  | zero => simp only [term]; exact continuous_const
  | succ n ih =>
    simp only [term]
    apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous _ continuous_snd
    unfold Function.uncurry
    exact field_c L continuous_fst.fst continuous_snd
      (ih.comp (continuous_fst.fst.prodMk continuous_snd))

theorem integrand_c (n : ℕ) :
    Continuous (fun s => fieldOp L q s (term L x n q s)) :=
  field_c L continuous_const continuous_id ((term_c L x n).comp
    (continuous_const.prodMk continuous_id))

theorem term_d (n : ℕ) (t : ℝ) : HasDerivAt (term L x (n+1) q)
    (fieldOp L q t (term L x n q t)) t := by
  have h := integrand_c L x q n
  exact intervalIntegral.integral_hasDerivAt_right (h.intervalIntegrable _ _)
    h.stronglyMeasurable.stronglyMeasurableAtFilter h.continuousAt

def major (r : ℝ) (n : ℕ) := ‖x‖ * ((‖L‖ * r)^n / (n.factorial:ℝ))

theorem major_sum (r : ℝ) : Summable (major L x r) :=
  (Real.summable_pow_div_factorial _).mul_left _

theorem term_bound (n : ℕ) (t : ℝ) : ‖term L x n q t‖ ≤ major L x |t| n := by
  induction n generalizing t with
  | zero => simp [major,term]
  | succ n ih =>
    let f := fun s => fieldOp L q s (term L x n q s)
    let c := ‖L‖ * major L x |t| n
    have h : Continuous f := integrand_c L x q n
    have e : term L x (n+1) q t = t • ∫ u in (0:ℝ)..1, f (t*u) := by
      rw [intervalIntegral.smul_integral_comp_mul_left f t,mul_zero,mul_one]; rfl
    rw [e,norm_smul,Real.norm_eq_abs]
    apply le_trans (mul_le_mul_of_nonneg_left
      (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ) ≤ 1)) (abs_nonneg t))
    have hu : ∀ u ∈ Icc (0:ℝ) 1, ‖f (t*u)‖ ≤ c * u^n := by
      intro u hu
      refine (field_bound _ _ _ _).trans ((mul_le_mul_of_nonneg_left (ih (t*u)) (norm_nonneg _)).trans_eq ?_)
      simp only [c,major,abs_mul,abs_of_nonneg hu.1,mul_pow]; ring
    have hf : Continuous (fun u => f (t*u)) := h.comp (continuous_const.mul continuous_id)
    have hc : Continuous (fun u : ℝ => c * u^n) := by fun_prop
    have hi := intervalIntegral.integral_mono_on (μ := volume) (by norm_num : (0:ℝ) ≤ 1)
      (hf.norm.intervalIntegrable _ _) (hc.intervalIntegrable _ _) hu
    apply (mul_le_mul_of_nonneg_left hi (abs_nonneg t)).trans_eq
    rw [intervalIntegral.integral_const_mul,integral_pow,one_pow,zero_pow (by omega : n+1 ≠ 0),sub_zero]
    simp only [c,major,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ,div_mul_eq_div_div]
    ring

theorem localBound (r : ℝ) (n : ℕ) {s : ℝ} (hs : s ∈ Ioo (-r) r) :
    ‖term L x n q s‖ ≤ major L x r n := by
  apply (term_bound L x q n s).trans
  have ha := (abs_lt.mpr hs).le
  unfold major
  gcongr

theorem term_sum (t : ℝ) : Summable (fun n => term L x n q t) :=
  (major_sum L x |t|).of_norm_bounded (fun n => term_bound L x q n t)

def wave (t : ℝ) := ∑' n, term L x n q t

theorem wave_d (t : ℝ) :
    HasDerivAt (wave L x q) (fieldOp L q t (wave L x q t)) t := by
  let r := |t|+1
  have ht : t ∈ Ioo (-r) r := abs_lt.mp (by unfold r; linarith)
  have h := hasDerivAt_tsum_of_isPreconnected
    (g := fun n => term L x (n+1) q) (g' := fun n s => fieldOp L q s (term L x n q s))
    ((major_sum L x r).mul_left ‖L‖)
    isOpen_Ioo isPreconnected_Ioo (fun n s _ => term_d L x q n s)
    (fun n s hs => (field_bound L q s _).trans (mul_le_mul_of_nonneg_left
      (localBound L x q r n hs) (norm_nonneg _))) ht
    ((summable_nat_add_iff 1).mpr (term_sum L x q t)) ht
  have he : wave L x q = fun s => x + ∑' n, term L x (n+1) q s :=
    funext fun s => (term_sum L x q s).tsum_eq_zero_add
  rw [show fieldOp L q t (wave L x q t) = ∑' n, fieldOp L q t (term L x n q t)
    from (fieldOp L q t).map_tsum (term_sum L x q t),he]
  exact h.const_add x

@[simp] theorem wave_zero : wave L x q 0 = x := by
  rw [wave,(term_sum L x q 0).tsum_eq_zero_add]; simp [term]

theorem wave_param (t : ℝ) : Continuous (fun q => wave L x q t) := by
  apply continuous_tsum (u := major L x |t|) _ (major_sum L x |t|) _
  · intro n; exact (term_c L x n).comp (continuous_id.prodMk continuous_const)
  · exact fun n q => term_bound L x q n t

#print axioms wave_d
#print axioms wave_param
end Ballistic
