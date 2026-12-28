import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Absolute monotonicity in He and Qi, Problem 3

We define the functions by the integral representation in Theorem 5 (18),
after replacing the variable of integration by its complement in [0,1].
The theorem HeQi.series below also verifies equivalence with (17).

C.-Y. He and F. Qi, Open Journal of Mathematical Sciences 10 (2026), 296–305.
DOI 10.30538/oms2026.0287.
-/

noncomputable section
namespace HeQi
open Real Set Filter MeasureTheory
open scoped Topology Interval ContDiff
set_option maxHeartbeats 1700000

def AM (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ f ∧ ∀ (n : ℕ) (x : ℝ), 0 ≤ iteratedDeriv n f x

def M (w : ℝ → ℝ) (x : ℝ) := ∫ t in (0 : ℝ)..1, w t * exp (x*t)

def I (m n : ℕ) := M (fun t => t^m * (1-t)^n)

def S (m : ℕ) : ℕ → ℝ → ℝ
  | 0 => exp
  | n+1 => fun x => (n+1 : ℕ) * I m n x

theorem deriv_M {w : ℝ → ℝ} (hw : Continuous w) (x : ℝ) :
    HasDerivAt (M w) (M (fun t => w t * t) x) x := by
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun y t => w t * exp (y*t)) (F' := fun y t => w t * t * exp (y*t))
    (μ := volume) (a := 0) (b := 1) (s := Iio (x+1))
    (bound := fun t => |w t * t| * exp ((x+1)*t))
    (Iio_mem_nhds (by linarith : x < x+1)) ?_ ?_ ?_ ?_ ?_ ?_).2
  · exact Eventually.of_forall fun y =>
      (show Continuous (fun t => w t * exp (y*t)) by fun_prop).aestronglyMeasurable
  · exact (show Continuous (fun t => w t * exp (x*t)) by fun_prop).intervalIntegrable _ _
  · exact (show Continuous (fun t => w t * t * exp (x*t)) by fun_prop).aestronglyMeasurable
  · apply ae_of_all
    intro t ht y hy
    rw [uIoc_of_le zero_le_one] at ht
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul_of_nonneg_left
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_of_lt hy) ht.1.le))
      (by positivity)
  · exact (show Continuous (fun t => |w t * t| * exp ((x+1)*t)) by
      fun_prop).intervalIntegrable _ _
  · apply ae_of_all
    intro t _ y _
    convert (((hasDerivAt_id' y).mul_const t).exp.const_mul (w t)) using 1
    ring

theorem iter_M {w : ℝ → ℝ} (hw : Continuous w) (n : ℕ) :
    iteratedDeriv n (M w) = M (fun t => t^n*w t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext x
    rw [(deriv_M (w := fun t => t^n*w t) (by fun_prop) x).deriv]
    congr 2
    funext t
    ring

theorem smooth_M {w : ℝ → ℝ} (hw : Continuous w) : ContDiff ℝ ∞ (M w) := by
  apply contDiff_of_differentiable_iteratedDeriv
  intro n _
  rw [iter_M hw]
  exact fun x => (deriv_M (by fun_prop) x).differentiableAt

theorem am_M {w : ℝ → ℝ} (hw : Continuous w) (hn : ∀ t ∈ Icc (0:ℝ) 1, 0 ≤ w t) :
    AM (M w) := by
  refine ⟨smooth_M hw, fun n x => ?_⟩
  rw [iter_M hw]
  exact intervalIntegral.integral_nonneg zero_le_one fun t ht =>
    mul_nonneg (mul_nonneg (pow_nonneg ht.1 n) (hn t ht)) (exp_pos _).le

theorem am_exp : AM exp := by
  refine ⟨Real.contDiff_exp, fun n x => ?_⟩
  have h : iteratedDeriv n exp = exp := by
    induction n with
    | zero => simp
    | succ n ih => rw [iteratedDeriv_succ, ih, Real.deriv_exp]
  rw [h]
  exact (exp_pos _).le

theorem smoothAt {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (n : ℕ) (x : ℝ) :
    ContDiffAt ℝ n f x := hf.contDiffAt.of_le (by rw [← WithTop.coe_natCast]; exact WithTop.coe_le_coe.mpr le_top)

theorem AM.sum {f g : ℝ → ℝ} (hf : AM f) (hg : AM g) : AM (fun x => f x + g x) := by
  refine ⟨hf.1.add hg.1, fun n x => ?_⟩
  rw [iteratedDeriv_fun_add (smoothAt hf.1 n x) (smoothAt hg.1 n x)]
  exact add_nonneg (hf.2 n x) (hg.2 n x)

theorem AM.prod {f g : ℝ → ℝ} (hf : AM f) (hg : AM g) : AM (fun x => f x * g x) := by
  refine ⟨hf.1.mul hg.1, fun n x => ?_⟩
  rw [iteratedDeriv_fun_mul (smoothAt hf.1 n x) (smoothAt hg.1 n x)]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (by positivity) (hf.2 i x)) (hg.2 _ x)

theorem AM.scale {f : ℝ → ℝ} (hf : AM f) {c : ℝ} (hc : 0 ≤ c) : AM (fun x => c * f x) := by
  refine ⟨contDiff_const.mul hf.1, fun n x => ?_⟩
  rw [iteratedDeriv_const_mul (smoothAt hf.1 n x)]
  exact mul_nonneg hc (hf.2 n x)

theorem am_I (m n : ℕ) : AM (I m n) :=
  am_M (by fun_prop) fun t ht =>
    mul_nonneg (pow_nonneg ht.1 _) (pow_nonneg (sub_nonneg.mpr ht.2) _)

theorem am_S (m n : ℕ) : AM (S m n) := by
  cases n with
  | zero => exact am_exp
  | succ n => exact (am_I m n).scale (by positivity)


/-- Integrate a two-term linear inequality against any derivative of the exponential. -/
theorem iter_mono {a b c d : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d) (u v p q : ℝ)
    (h : ∀ t ∈ Icc (0:ℝ) 1, a t*u+b t*v ≤ c t*p+d t*q) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (M a) x*u + iteratedDeriv n (M b) x*v ≤
      iteratedDeriv n (M c) x*p + iteratedDeriv n (M d) x*q := by
  have hi (w : ℝ → ℝ) (hw : Continuous w) (r : ℝ) :
      IntervalIntegrable (fun t => t^n*w t*exp (x*t)*r) volume 0 1 :=
    (show Continuous (fun t => t^n*w t*exp (x*t)*r) by fun_prop).intervalIntegrable _ _
  rw [iter_M ha, iter_M hb, iter_M hc, iter_M hd]
  unfold M
  simp only [← intervalIntegral.integral_mul_const]
  rw [← intervalIntegral.integral_add (hi a ha u) (hi b hb v),
      ← intervalIntegral.integral_add (hi c hc p) (hi d hd q)]
  apply intervalIntegral.integral_mono_on zero_le_one
    ((hi a ha u).add (hi b hb v)) ((hi c hc p).add (hi d hd q))
  intro t ht
  have hn := mul_nonneg (pow_nonneg ht.1 n) (exp_pos (x*t)).le
  convert mul_le_mul_of_nonneg_left (h t ht) hn using 1 <;> ring

/-- A symmetric, nonnegative kernel implies absolute monotonicity. -/
theorem am_kernel {a b c d : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (hc : Continuous c) (hd : Continuous d)
    (h : ∀ t ∈ Icc (0:ℝ) 1, ∀ u ∈ Icc (0:ℝ) 1,
      c t*d u + d t*c u ≤ a t*b u + b t*a u) :
    AM (fun x => M a x*M b x - M c x*M d x) := by
  have sa := smooth_M ha
  have sb := smooth_M hb
  have sc := smooth_M hc
  have sd := smooth_M hd
  have hsym : AM (fun x => (M a x*M b x + M b x*M a x) -
      (M c x*M d x + M d x*M c x)) := by
    have s₁ := (sa.mul sb).add (sb.mul sa)
    have s₂ := (sc.mul sd).add (sd.mul sc)
    refine ⟨s₁.sub s₂, fun n x => ?_⟩
    rw [iteratedDeriv_fun_sub (smoothAt s₁ n x) (smoothAt s₂ n x),
        iteratedDeriv_fun_add (smoothAt (sa.mul sb) n x) (smoothAt (sb.mul sa) n x),
        iteratedDeriv_fun_add (smoothAt (sc.mul sd) n x) (smoothAt (sd.mul sc) n x),
        iteratedDeriv_fun_mul (smoothAt sa n x) (smoothAt sb n x),
        iteratedDeriv_fun_mul (smoothAt sb n x) (smoothAt sa n x),
        iteratedDeriv_fun_mul (smoothAt sc n x) (smoothAt sd n x),
        iteratedDeriv_fun_mul (smoothAt sd n x) (smoothAt sc n x),
        sub_nonneg, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    simp only [mul_assoc, ← mul_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply iter_mono hc hd ha hb
    intro t ht
    rw [mul_comm (c t), mul_comm (d t), mul_comm (a t), mul_comm (b t)]
    apply iter_mono hd hc hb ha
    intro u hu
    rw [mul_comm (d u), mul_comm (c u), mul_comm (b u), mul_comm (a u)]
    exact h t ht u hu
  convert hsym.scale (show (0:ℝ) ≤ 1/2 by norm_num) using 1
  funext x
  ring


theorem am_difference {a b : ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ t ∈ Icc (0:ℝ) 1, b t ≤ a t) : AM (fun x => M a x - M b x) := by
  convert am_M (ha.sub hb) (fun t ht => sub_nonneg.mpr (h t ht)) using 1
  funext x
  unfold M
  simp only [sub_mul]
  rw [intervalIntegral.integral_sub
    ((show Continuous (fun t => a t * exp (x*t)) by fun_prop).intervalIntegrable _ _)
    ((show Continuous (fun t => b t * exp (x*t)) by fun_prop).intervalIntegrable _ _)]

theorem am_cross (m n k l : ℕ) :
    AM (fun x => I m (n+l) x * I (m+k) n x - I m n x * I (m+k) (n+l) x) := by
  unfold I
  apply am_kernel (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  intro t ht u hu
  have hw := mul_nonneg
    (mul_nonneg (pow_nonneg ht.1 m) (pow_nonneg (sub_nonneg.mpr ht.2) n))
    (mul_nonneg (pow_nonneg hu.1 m) (pow_nonneg (sub_nonneg.mpr hu.2) n))
  have hp : 0 ≤ (t^k-u^k)*((1-u)^l-(1-t)^l) := by
    rcases le_total u t with hut | htu
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu.1 hut _))
        (sub_nonneg.mpr (pow_le_pow_left₀ (sub_nonneg.mpr ht.2)
          (sub_le_sub_left hut _) _))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ ht.1 htu _))
        (sub_nonpos.mpr (pow_le_pow_left₀ (sub_nonneg.mpr hu.2)
          (sub_le_sub_left htu _) _))
  simp only [pow_add]
  apply sub_nonneg.mp
  convert mul_nonneg hw hp using 1
  ring

/-- Problem 3 (27), also allowing zero increments. -/
theorem heqi_G (m n k l : ℕ) :
    AM (fun x => S m (n+l) x * S (m+k) n x - S m n x * S (m+k) (n+l) x) := by
  cases n with
  | succ n =>
    rw [Nat.succ_add]
    convert (am_cross m n k l).scale
      (show 0 ≤ ((n+l+1:ℕ):ℝ) * ((n+1:ℕ):ℝ) by positivity) using 1
    funext x
    simp only [S]
    ring
  | zero =>
    rw [Nat.zero_add]
    cases l with
    | zero =>
      convert am_exp.scale (show (0:ℝ) ≤ 0 by exact le_rfl) using 1
      funext x
      simp [S]
    | succ l =>
      have h : AM (fun x => I m l x - I (m+k) l x) := by
        unfold I
        apply am_difference (by fun_prop) (by fun_prop)
        intro t ht
        exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one ht.1 ht.2 (by omega))
          (pow_nonneg (sub_nonneg.mpr ht.2) _)
      convert (am_exp.prod h).scale (show 0 ≤ ((l+1:ℕ):ℝ) by positivity) using 1
      funext x
      simp only [S]
      ring


theorem along {t u : ℝ} (ht : 0 ≤ t) (hu : 0 ≤ u) (a r s : ℕ) :
    t^(a+s)*u^(a+r) + t^(a+r)*u^(a+s) ≤
      t^(a+r+s)*u^a + t^a*u^(a+r+s) := by
  have hp : 0 ≤ (t^r-u^r)*(t^s-u^s) := by
    rcases le_total u t with hut | htu
    · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hu hut _))
        (sub_nonneg.mpr (pow_le_pow_left₀ hu hut _))
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (pow_le_pow_left₀ ht htu _))
        (sub_nonpos.mpr (pow_le_pow_left₀ ht htu _))
  simp only [pow_add]
  apply sub_nonneg.mp
  convert mul_nonneg (mul_nonneg (pow_nonneg ht a) (pow_nonneg hu a)) hp using 1
  ring

theorem am_first (n a r s : ℕ) : AM (fun x =>
    I (a+r+s) n x * I a n x - I (a+s) n x * I (a+r) n x) := by
  unfold I
  apply am_kernel (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  intro t ht u hu
  have hw := mul_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) n)
    (pow_nonneg (sub_nonneg.mpr hu.2) n)
  convert mul_le_mul_of_nonneg_right (along ht.1 hu.1 a r s) hw using 1 <;> ring

/-- Problem 3 (28), with weak majorization inequalities at the endpoints too. -/
theorem heqi_H (n a b c d : ℕ) (hab : a ≤ b) (hac : a ≤ c) (he : a+d = b+c) :
    AM (fun x => S d (n+1) x * S a (n+1) x - S c (n+1) x * S b (n+1) x) := by
  have h := am_first n a (b-a) (c-a)
  rw [show a+(b-a)+(c-a)=d by omega, show a+(c-a)=c by omega,
      show a+(b-a)=b by omega] at h
  convert h.scale (show 0 ≤ ((n+1:ℕ):ℝ)^2 by positivity) using 1
  funext x
  simp only [S]
  ring

theorem am_second (m a r s : ℕ) : AM (fun x =>
    I m (a+r+s) x * I m a x - I m (a+s) x * I m (a+r) x) := by
  unfold I
  apply am_kernel (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  intro t ht u hu
  have hw := mul_nonneg (pow_nonneg ht.1 m) (pow_nonneg hu.1 m)
  convert mul_le_mul_of_nonneg_right
    (along (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2) a r s) hw using 1 <;> ring


/-- An integration by parts identity, including both exceptional endpoints. -/
theorem I_rec (m n : ℕ) (x : ℝ) :
    x * I m n x = (if n = 0 then exp x else 0) - (if m = 0 then 1 else 0) +
      (n : ℝ) * I m (n-1) x - (m : ℝ) * I (m-1) n x := by
  let f (i j : ℕ) (t : ℝ) := t^i * (1-t)^j * exp (x*t)
  have hi (i j : ℕ) (r : ℝ) : IntervalIntegrable (fun t => r * f i j t) volume 0 1 :=
    (show Continuous (fun t => r * f i j t) by unfold f; fun_prop).intervalIntegrable _ _
  have hd (t : ℝ) :
      HasDerivAt (f m n) (x * f m n t + m * f (m-1) n t - n * f m (n-1) t) t := by
    unfold f
    convert ((hasDerivAt_pow m t).mul (((hasDerivAt_id' t).const_sub 1).pow n)).mul
      ((hasDerivAt_id' t).const_mul x).exp using 1
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f' := fun t => x * f m n t + m * f (m-1) n t - n * f m (n-1) t)
    (fun t _ => hd t) (((hi m n x).add (hi (m-1) n m)).sub (hi m (n-1) n))
  rw [intervalIntegral.integral_sub ((hi m n x).add (hi (m-1) n m)) (hi m (n-1) n),
      intervalIntegral.integral_add (hi m n x) (hi (m-1) n m),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
  have hone : f m n 1 = (if n = 0 then exp x else 0) := by cases n <;> simp [f]
  have hzero : f m n 0 = (if m = 0 then 1 else 0) := by cases m <;> simp [f]
  rw [hone, hzero] at h
  change x * I m n x + (m:ℝ) * I (m-1) n x - (n:ℝ) * I m (n-1) x = _ at h
  linear_combination h


/-- The optimal coefficient in (30) is admissible, including zero at a = 0. -/
theorem heqi_K_opt (m a b c d : ℕ) (hab : a < b) (hbc : b ≤ c) (he : a+d = b+c) :
    AM (fun x => S m d x * S m a x -
      (((a:ℝ)*d) / ((b:ℝ)*c)) * (S m c x * S m b x)) := by
  cases a with
  | zero =>
    simpa using (am_S m d).prod (am_S m 0)
  | succ a =>
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b ≠ 0 by omega)
    obtain ⟨c, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show c ≠ 0 by omega)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
    have h := am_second m a (b-a) (c-a)
    rw [show a+(b-a)+(c-a)=d by omega, show a+(c-a)=c by omega,
        show a+(b-a)=b by omega] at h
    convert h.scale (show 0 ≤ ((a+1:ℕ):ℝ) * ((d+1:ℕ):ℝ) by positivity) using 1
    funext x
    simp only [S, Nat.cast_succ]
    field_simp

theorem am_lower {f g : ℝ → ℝ} {A B : ℝ} (hg : AM g)
    (h : AM (fun x => f x - A * g x)) (hBA : B ≤ A) :
    AM (fun x => f x - B * g x) := by
  convert h.sum (hg.scale (sub_nonneg.mpr hBA)) using 1
  funext x
  ring

theorem heqi_K_sufficient (m a b c d : ℕ) (hab : a < b) (hbc : b ≤ c)
    (he : a+d = b+c) (B : ℝ) (hB : B ≤ ((a:ℝ)*d) / ((b:ℝ)*c)) :
    AM (fun x => S m d x * S m a x - B * (S m c x * S m b x)) :=
  am_lower ((am_S m c).prod (am_S m b)) (heqi_K_opt m a b c d hab hbc he) hB


/-- The recurrence in terms of the original functions. -/
theorem S_rec (m i : ℕ) (x : ℝ) :
    S m i x = x * I m i x + (if m = 0 then 1 else 0) + (m:ℝ) * I (m-1) i x := by
  rw [I_rec]
  cases i with
  | zero => simp [S]; ring
  | succ i => simp [S]; ring

def T (m n : ℕ) (x : ℝ) := S m n x / (n.factorial : ℝ)

theorem T_succ (m n : ℕ) (x : ℝ) :
    T m (n+1) x = I m n x / (n.factorial : ℝ) := by
  have h : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp only [T, S, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem am_shift (m a c : ℕ) (hac : a ≤ c) :
    AM (fun x => I m a x * S m c x - S m a x * I m c x) := by
  cases m with
  | zero =>
    have h : AM (fun x => I 0 a x - I 0 c x) := by
      unfold I
      apply am_difference (by fun_prop) (by fun_prop)
      intro t ht
      simp only [pow_zero, one_mul]
      exact pow_le_pow_of_le_one (sub_nonneg.mpr ht.2) (sub_le_self _ ht.1) hac
    convert h using 1
    funext x
    rw [S_rec, S_rec]
    simp only [if_true, Nat.cast_zero]
    ring
  | succ m =>
    have h := am_cross m a 1 (c-a)
    rw [Nat.add_sub_of_le hac] at h
    convert h.scale (show 0 ≤ ((m+1:ℕ):ℝ) by positivity) using 1
    funext x
    rw [S_rec, S_rec]
    simp only [Nat.succ_ne_zero, Nat.succ_sub_one, if_false]
    ring

theorem am_step (m a c : ℕ) (hac : a ≤ c) :
    AM (fun x => T m (a+1) x * T m c x - T m a x * T m (c+1) x) := by
  have ha : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hc : (0:ℝ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  convert (am_shift m a c hac).scale
    (show 0 ≤ 1 / ((a.factorial:ℝ) * c.factorial) by positivity) using 1
  funext x
  rw [T_succ, T_succ]
  unfold T
  field_simp


/-- Telescope after factorial normalization. -/
theorem am_walk (m a c r : ℕ) (h : a+r ≤ c) :
    AM (fun x => T m (a+r) x * T m c x - T m a x * T m (c+r) x) := by
  induction r generalizing a with
  | zero =>
    convert am_exp.scale (show (0:ℝ) ≤ 0 by exact le_rfl) using 1
    funext x
    simp
  | succ r ih =>
    have h₁ := ih (a+1) (by omega)
    rw [show a+1+r=a+r.succ by omega] at h₁
    have h₂ := am_step m a (c+r) (by omega)
    convert h₁.sum h₂ using 1
    funext x
    rw [show c+r.succ=c+r+1 by omega]
    ring

theorem heqi_J_opt (m a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (he : a+d = b+c) :
    AM (fun x => S m c x * S m b x -
      ((b.factorial:ℝ) * c.factorial / ((a.factorial:ℝ) * d.factorial)) *
        (S m d x * S m a x)) := by
  have h := am_walk m a c (b-a) (by omega)
  rw [show a+(b-a)=b by omega, show c+(b-a)=d by omega] at h
  have ha : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hb : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hc : (0:ℝ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  have hd : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  convert h.scale (show 0 ≤ (b.factorial:ℝ) * c.factorial by positivity) using 1
  funext x
  unfold T
  field_simp

theorem heqi_J_sufficient (m a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (he : a+d = b+c) (A : ℝ)
    (hA : A ≤ ((b.factorial:ℝ)*c.factorial) / ((a.factorial:ℝ)*d.factorial)) :
    AM (fun x => S m c x * S m b x - A * (S m d x * S m a x)) :=
  am_lower ((am_S m d).prod (am_S m a)) (heqi_J_opt m a b c d hab hbc he) hA


/-- The range requirement in the original question for the constant in (29). -/
theorem A_range (a b c d : ℕ) (hab : a < b) (hbc : b ≤ c) (he : a+d = b+c) :
    ((b.factorial:ℝ)*c.factorial) / ((a.factorial:ℝ)*d.factorial) ∈ Ioo (0:ℝ) 1 := by
  have aux (i j r : ℕ) (hij : i+r+1 ≤ j) :
      (i+r+1).factorial * j.factorial < i.factorial * (j+r+1).factorial := by
    induction r generalizing i with
    | zero =>
      simp only [Nat.add_zero, Nat.factorial_succ]
      have hp := Nat.mul_lt_mul_of_pos_right (show i+1 < j+1 by omega)
        (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos j))
      convert hp using 1 <;> ring
    | succ r ih =>
      have hs := ih (i+1) (by omega)
      rw [show i+1+r+1=i+r.succ+1 by omega] at hs
      apply lt_trans hs
      rw [show j+r.succ+1=(j+r+1)+1 by omega, Nat.factorial_succ i, Nat.factorial_succ (j+r+1)]
      have hp := Nat.mul_lt_mul_of_pos_right (show i+1 < j+r+1+1 by omega)
        (Nat.mul_pos (Nat.factorial_pos i) (Nat.factorial_pos (j+r+1)))
      convert hp using 1 <;> ring
  have ha : (0:ℝ) < a.factorial := by exact_mod_cast Nat.factorial_pos a
  have hb : (0:ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  have hc : (0:ℝ) < c.factorial := by exact_mod_cast Nat.factorial_pos c
  have hd : (0:ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  refine ⟨by positivity, (div_lt_one (mul_pos ha hd)).mpr ?_⟩
  have h := aux a c (b-a-1) (by omega)
  rw [show a+(b-a-1)+1=b by omega, show c+(b-a-1)+1=d by omega] at h
  exact_mod_cast h

/-- In (30) the optimal coefficient lies in [0,1), and is positive exactly for a > 0. -/
theorem B_range (a b c d : ℕ) (hab : a < b) (hbc : b ≤ c) (he : a+d = b+c) :
    (((a:ℝ)*d) / ((b:ℝ)*c) ∈ Ico (0:ℝ) 1) ∧
    (0 < ((a:ℝ)*d) / ((b:ℝ)*c) ↔ 0 < a) := by
  have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hc : (0:ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  refine ⟨⟨by positivity, (div_lt_one (mul_pos hb hc)).mpr ?_⟩, ?_⟩
  · have he' : (a:ℝ)+d = b+c := by exact_mod_cast he
    have h₁ : (a:ℝ) < b := by exact_mod_cast hab
    have h₂ : (a:ℝ) < c := by exact_mod_cast (show a < c by omega)
    nlinarith [mul_pos (sub_pos.mpr h₁) (sub_pos.mpr h₂)]
  · constructor
    · intro h
      by_contra! ha
      rw [show a=0 by omega] at h
      simp at h
    · intro ha
      positivity


/-- Leading coefficient at the right endpoint, by integration by parts. -/
theorem scaled_I (m n : ℕ) :
    Tendsto (fun u : ℝ => exp (-u) * u^(n+1) * I m n u) atTop (𝓝 (n.factorial:ℝ)) := by
  have hpos : Tendsto (fun u : ℝ => exp (-u) * u^n *
      ((if n = 0 then exp u else 0) + (n:ℝ) * I m (n-1) u)) atTop
      (𝓝 (n.factorial:ℝ)) := by
    cases n with
    | zero =>
      simp [←Real.exp_add]
    | succ n =>
      have h := (scaled_I m n).const_mul ((n+1:ℕ):ℝ)
      rw [Nat.factorial_succ,Nat.cast_mul]
      refine h.congr (fun u => ?_)
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, zero_add]
      ring
  have hneg : Tendsto (fun u : ℝ => exp (-u) * u^n *
      ((if m = 0 then 1 else 0) + (m:ℝ) * I (m-1) n u)) atTop (𝓝 0) := by
    cases m with
    | zero =>
      simpa [mul_comm] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero n
    | succ m =>
      have h := ((scaled_I m n).div_atTop (tendsto_id (α:=ℝ))).const_mul ((m+1:ℕ):ℝ)
      rw [mul_zero] at h
      refine h.congr' ?_
      filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
      simp only [id_eq,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,zero_add,pow_succ]
      field_simp
  have h := hpos.sub hneg
  rw [sub_zero] at h
  refine h.congr (fun u => ?_)
  dsimp
  rw [pow_succ]
  linear_combination - exp (-u) * u^n * I_rec m n u
termination_by m+n
decreasing_by all_goals omega

theorem scaled_S_pos (m i : ℕ) :
    Tendsto (fun u : ℝ => exp (-u) * u^i * S m i u) atTop (𝓝 (i.factorial:ℝ)) := by
  cases i with
  | zero =>
    simp [S,←Real.exp_add]
  | succ i =>
    have h := (scaled_I m i).const_mul ((i+1:ℕ):ℝ)
    rw [Nat.factorial_succ,Nat.cast_mul]
    refine h.congr (fun u => ?_)
    simp only [S]
    ring

theorem I_reflect (m n : ℕ) (u : ℝ) : I m n (-u) = exp (-u) * I n m u := by
  let f := fun t : ℝ => t^m * (1-t)^n * exp (-u*t)
  have h := intervalIntegral.integral_comp_sub_left (a:=0) (b:=1) f 1
  rw [sub_self,sub_zero] at h
  change (∫ t in (0:ℝ)..1, f t) = _
  rw [← h, I, M, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only [f]
  rw [sub_sub_cancel,show -u * (1-t) = -u + u*t by ring,Real.exp_add]
  ring

theorem scaled_S_neg (m i : ℕ) :
    Tendsto (fun u : ℝ => u^(m+1) * S m i (-u)) atTop (𝓝 ((i:ℝ) * m.factorial)) := by
  cases i with
  | zero =>
    simpa [S] using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (m+1)
  | succ i =>
    have h := (scaled_I i m).const_mul ((i+1:ℕ):ℝ)
    refine h.congr (fun u => ?_)
    simp only [S,I_reflect m i]
    ring

/-- Testing the zeroth derivative at the right endpoint forces the factorial bound. -/
theorem heqi_J_necessary (m a b c d : ℕ) (he : a+d = b+c) (A : ℝ)
    (h : AM (fun x => S m c x * S m b x - A * (S m d x * S m a x))) :
    A ≤ ((b.factorial:ℝ) * c.factorial) / ((a.factorial:ℝ) * d.factorial) := by
  have ha : 0 < (a.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hd : 0 < (d.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [le_div_iff₀ (mul_pos ha hd)]
  have ht := scaled_S_pos m
  refine le_of_tendsto_of_tendsto (((ht a).mul (ht d)).const_mul A) ((ht b).mul (ht c)) ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
  have hx := h.2 0 u
  rw [iteratedDeriv_zero] at hx
  calc
    _ = exp (-u)^2 * u^(a+d) * (A * (S m d u * S m a u)) := by rw [pow_add]; ring
    _ ≤ exp (-u)^2 * u^(a+d) * (S m c u * S m b u) :=
      mul_le_mul_of_nonneg_left (sub_nonneg.mp hx) (by positivity)
    _ = _ := by rw [he,pow_add]; ring

/-- Testing the zeroth derivative at the left endpoint also covers a = 0. -/
theorem heqi_K_necessary (m a b c d : ℕ) (hb : 0 < b) (hc : 0 < c) (B : ℝ)
    (h : AM (fun x => S m d x * S m a x - B * (S m c x * S m b x))) :
    B ≤ ((a:ℝ) * d) / ((b:ℝ) * c) := by
  have hm : 0 < (m.factorial:ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have ht := scaled_S_neg m
  have hl : B * (((b:ℝ) * m.factorial) * (c * (m.factorial:ℝ))) ≤
      ((a:ℝ) * m.factorial) * (d * (m.factorial:ℝ)) := by
    refine le_of_tendsto_of_tendsto (((ht b).mul (ht c)).const_mul B) ((ht a).mul (ht d)) ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with u hu
    have hx := h.2 0 (-u)
    rw [iteratedDeriv_zero] at hx
    calc
      _ = (u^(m+1))^2 * (B * (S m c (-u) * S m b (-u))) := by ring
      _ ≤ (u^(m+1))^2 * (S m d (-u) * S m a (-u)) :=
        mul_le_mul_of_nonneg_left (sub_nonneg.mp hx) (sq_nonneg _)
      _ = _ := by ring
  rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hb) (Nat.cast_pos.mpr hc))]
  apply le_of_mul_le_mul_right _ (mul_pos hm hm)
  convert hl using 1 <;> ring

/-- Problem 3, equation (29), with all real coefficients. -/
theorem heqi_J (m a b c d : ℕ) (hab : a ≤ b) (hbc : b ≤ c)
    (he : a+d = b+c) (A : ℝ) :
    AM (fun x => S m c x * S m b x - A * (S m d x * S m a x)) ↔
      A ≤ ((b.factorial:ℝ)*c.factorial) / ((a.factorial:ℝ)*d.factorial) :=
  ⟨heqi_J_necessary m a b c d he A, heqi_J_sufficient m a b c d hab hbc he A⟩

/-- Problem 3, equation (30), with all real coefficients. -/
theorem heqi_K (m a b c d : ℕ) (hab : a < b) (hbc : b ≤ c)
    (he : a+d = b+c) (B : ℝ) :
    AM (fun x => S m d x * S m a x - B * (S m c x * S m b x)) ↔
      B ≤ ((a:ℝ)*d) / ((b:ℝ)*c) :=
  ⟨heqi_K_necessary m a b c d (by omega) (by omega) B,
    heqi_K_sufficient m a b c d hab hbc he B⟩

/-- No positive coefficient works in (30) when the smaller outer index is zero. -/
theorem heqi_K_zero (m b c d : ℕ) (hb : 0 < b) (hc : 0 < c) (B : ℝ) (hB : 0 < B) :
    ¬ AM (fun x => S m d x * S m 0 x - B * (S m c x * S m b x)) := by
  intro h
  have := heqi_K_necessary m 0 b c d hb hc B h
  simp at this
  exact hB.not_ge this

end HeQi

#print axioms HeQi.heqi_G
#print axioms HeQi.heqi_H
#print axioms HeQi.heqi_J
#print axioms HeQi.heqi_K
#print axioms HeQi.heqi_K_zero
#print axioms HeQi.A_range
#print axioms HeQi.B_range
end

noncomputable section
namespace HeQi
open Real Filter MeasureTheory
open scoped Nat
set_option maxHeartbeats 2500000

private theorem expSum (x : ℝ) :
    HasSum (fun j : ℕ => x^j / (j.factorial:ℝ)) (exp x) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp x

theorem betaNat (m n : ℕ) :
    I m n 0 = (m.factorial:ℝ) * (n.factorial:ℝ) / (m+n+1).factorial := by
  induction m generalizing n with
  | zero =>
    have h := I_rec 0 (n+1) 0
    simp at h
    rw [zero_add, Nat.factorial_succ, Nat.factorial_zero]
    push_cast
    have hn : (0:ℝ) < n.factorial := by positivity
    field_simp
    nlinarith
  | succ m ih =>
    have h := I_rec (m+1) (n+1) 0
    simp only [zero_mul, Nat.succ_ne_zero, if_false, sub_zero, zero_add, Nat.add_sub_cancel,
      Nat.cast_add, Nat.cast_one] at h
    rw [ih (n+1)] at h
    rw [show m+1+n+1=m+(n+1)+1 by omega,Nat.factorial_succ]
    rw [Nat.factorial_succ n] at h
    push_cast at *
    have hp : (0:ℝ) < (m+(n+1)+1).factorial := by positivity
    field_simp at h ⊢
    nlinarith

private theorem momentSeries (m n : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => x^j / (j.factorial:ℝ) * I (m+j) n 0) (I m n x) := by
  let w (t : ℝ) := t^m * (1-t)^n
  let F (j : ℕ) (t : ℝ) := w t * ((x*t)^j / (j.factorial:ℝ))
  let B (j : ℕ) (t : ℝ) := |w t| * (|x*t|^j / (j.factorial:ℝ))
  have hb (t : ℝ) : HasSum (fun j => B j t) (|w t| * exp |x*t|) :=
    (expSum |x*t|).mul_left _
  have hi : IntervalIntegrable (fun t => ∑' j, B j t) volume 0 1 := by
    simp_rw [fun t => (hb t).tsum_eq]
    exact (show Continuous (fun t => |w t| * exp |x*t|) by unfold w; fun_prop).intervalIntegrable _ _
  have hs : HasSum (fun j => ∫ t in (0 : ℝ)..1, F j t) (I m n x) := by
    unfold I M
    refine intervalIntegral.hasSum_integral_of_dominated_convergence (F:=F) B ?_ ?_ ?_ hi ?_
    · exact fun j => (show Continuous (F j) by unfold F w; fun_prop).aestronglyMeasurable
    · intro j
      refine Eventually.of_forall fun t _ => ?_
      simp [F,B,Real.norm_eq_abs,abs_mul]
    · exact Eventually.of_forall fun t _ => (hb t).summable
    · exact Eventually.of_forall fun t _ => (expSum (x*t)).mul_left (w t)
  refine hs.congr_fun (fun j => ?_)
  unfold I M
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  simp only [F,w,zero_mul,Real.exp_zero,mul_one,pow_add,mul_pow]
  ring

/-- The Maclaurin series (17) agrees with the integral (18), including index zero. -/
theorem series (m i : ℕ) (x : ℝ) :
    HasSum (fun j : ℕ => x^j / ((j.factorial:ℝ) * (Nat.choose (j+m+i) i:ℝ))) (S m i x) := by
  cases i with
  | zero => simpa [S] using expSum x
  | succ n =>
    rw [S]
    refine ((momentSeries m n x).mul_left ((n+1:ℕ):ℝ)).congr_fun (fun j => ?_)
    rw [betaNat,show j+m+(n+1)=m+j+n+1 by omega]
    have h : (Nat.choose (m+j+n+1) (n+1):ℝ) * ((m+j).factorial:ℝ) *
        ((n+1).factorial:ℝ) = ((m+j+n+1).factorial:ℝ) := by
      rw [show m+j+n+1=m+j+(n+1) by omega]
      exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial (m+j) (n+1)
    have hc : (0:ℝ) < (Nat.choose (m+j+n+1) (n+1):ℝ) := by
      exact_mod_cast Nat.choose_pos (show n+1 ≤ m+j+n+1 by omega)
    rw [Nat.factorial_succ n] at h
    push_cast at h ⊢
    rw [← h]
    field_simp

#print axioms series
end HeQi
end

/-!
# Three specializations in Qi, arXiv:2512.15797v4, §12.7.1.5

The second index in (12.7.2) is n and the hypothesis there is n ≥ 1.
We retain the letters S for the quantities of He and Qi (17)–(18).
-/

noncomputable section
namespace HeQi

theorem fifth_G (n : ℕ) :
    AM (fun x => S 0 (n+1) x * S 1 n x - S 1 (n+1) x * S 0 n x) := by
  convert heqi_G 0 n 1 1 using 1
  funext x
  simp only [Nat.zero_add]
  ring

theorem fifth_H (n : ℕ) (hn : 0 < n) :
    AM (fun x => S 2 n x * S 0 n x - S 1 n x ^ 2) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simpa only [sq] using heqi_H k 0 1 1 2 (by decide) (by decide) rfl

theorem fifth_J (n : ℕ) :
    AM (fun x => S 1 (n+1) x ^ 2 -
      ((n:ℝ)+1) / ((n:ℝ)+2) * (S 1 (n+2) x * S 1 n x)) := by
  simp only [sq]
  apply (heqi_J 1 n (n+1) (n+1) (n+2) (by omega) le_rfl (by omega) _).mpr
  apply le_of_eq
  have hn : (0:ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp
  ring

end HeQi

#print axioms HeQi.fifth_G
#print axioms HeQi.fifth_H
#print axioms HeQi.fifth_J
end

noncomputable section
namespace HeQi

/-- The series from (17), without using the integral in its definition. -/
def P (m i : ℕ) (x : ℝ) : ℝ :=
  ∑' j : ℕ, x^j / ((j.factorial:ℝ) * (Nat.choose (j+m+i) i:ℝ))

theorem series_eq : P = S := by
  funext m i x
  exact (series m i x).tsum_eq

/-- All three functions in Qi's Fifth Conjecture, in series notation. -/
theorem fifth :
    (∀ n : ℕ, 0 < n → AM (fun x =>
      P 0 (n+1) x * P 1 n x - P 1 (n+1) x * P 0 n x)) ∧
    (∀ n : ℕ, 0 < n → AM (fun x =>
      P 2 n x * P 0 n x - P 1 n x ^ 2)) ∧
    (∀ n : ℕ, AM (fun x => P 1 (n+1) x ^ 2 -
      ((n:ℝ)+1) / ((n:ℝ)+2) * (P 1 (n+2) x * P 1 n x))) := by
  rw [series_eq]
  exact ⟨fun n _ => fifth_G n, fifth_H, fifth_J⟩

end HeQi
end

#print axioms HeQi.fifth
