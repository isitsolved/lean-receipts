import QiSix
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Derivatives at zero of arbitrary powers of the arcsine quotient

All coefficients below are defined by actual iterated derivatives.
The differential equation for the derivative of arcsine gives exact
recurrences, independent of the choice of power or truncation order.
-/
open Filter Real
open scoped Topology ContDiff
noncomputable section
namespace QiGeneral
set_option maxHeartbeats 2200000

def C (f : ℝ → ℝ) (n : ℕ) : ℝ := iteratedDeriv n f 0 / n.factorial

theorem factpos (n : ℕ) : 0 < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)

@[simp] theorem C0 (f : ℝ → ℝ) : C f 0 = f 0 := by simp [C]

theorem Ceq {f g : ℝ → ℝ} (h : f =ᶠ[𝓝 0] g) (n : ℕ) : C f n = C g n := by
  unfold C
  rw [h.iteratedDeriv_eq n]

theorem Cder (f : ℝ → ℝ) (n : ℕ) :
    C (deriv f) n = ((n:ℝ)+1) * C f (n+1) := by
  simp only [C, iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have := factpos n
  field_simp

theorem Cmul {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    C (fun x => f x * g x) n =
      ∑ i ∈ Finset.range (n+1), C f i * C g (n-i) := by
  unfold C
  rw [iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have hic : (n.choose i:ℝ) * i.factorial * (n-i).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial
      (Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  have hn := factpos n
  have hi' := factpos i
  have hd := factpos (n-i)
  field_simp
  linear_combination (iteratedDeriv i f 0 * iteratedDeriv (n-i) g 0) * hic

theorem Cx {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    C (fun x => x * f x) (n+1) = C f n := by
  rw [Cmul (f := fun x => x) analyticAt_id hf, Finset.sum_eq_single_of_mem 1
    (Finset.mem_range.mpr (Nat.succ_lt_succ (Nat.succ_pos n)))]
  · simp [C, iteratedDeriv_fun_id_zero]
  · intro b _ h
    simp [C, iteratedDeriv_fun_id_zero, h]

theorem Csub {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    C (fun x => f x - g x) n = C f n - C g n := by
  simp only [C, iteratedDeriv_fun_sub hf.contDiffAt hg.contDiffAt, sub_div]

theorem Cadd {f g : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0) (n : ℕ) :
    C (fun x => f x + g x) n = C f n + C g n := by
  simp only [C, iteratedDeriv_fun_add hf.contDiffAt hg.contDiffAt, add_div]

theorem Cscale {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (r : ℝ) (n : ℕ) :
    C (fun x => r * f x) n = r * C f n := by
  simp only [C, iteratedDeriv_const_mul hf.contDiffAt, mul_div_assoc]

theorem slopeAnalytic {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) :
    AnalyticAt ℝ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := hf
  exact ⟨p.fslope, hp.has_fpower_series_dslope_fslope⟩

theorem Cslope {f : ℝ → ℝ} (hf : AnalyticAt ℝ f 0) (n : ℕ) :
    C (dslope f 0) n = C f (n+1) := by
  have eq : (fun x : ℝ => f 0 + x * dslope f 0 x) = f := by
    funext x
    have h := sub_smul_dslope f 0 x
    rw [sub_zero, smul_eq_mul] at h
    rw [h]
    ring
  calc
    _ = C (fun x => x * dslope f 0 x) (n+1) := (Cx (slopeAnalytic hf) _).symm
    _ = C (fun x => f 0 + x * dslope f 0 x) (n+1) := by
      unfold C
      rw [iteratedDeriv_const_add (Nat.succ_pos n) (f 0)]
    _ = _ := by rw [eq]

def S : ℝ → ℝ := deriv Real.arcsin
def A : ℝ → ℝ := dslope Real.arcsin 0
theorem arcsinAn : AnalyticAt ℝ Real.arcsin 0 :=
  (Real.contDiffAt_arcsin (n := ω) (by norm_num) (by norm_num)).analyticAt
theorem sAn : AnalyticAt ℝ S 0 := arcsinAn.deriv
theorem aAn : AnalyticAt ℝ A 0 := slopeAnalytic arcsinAn
theorem sZero : S 0 = 1 := by simp [S, Real.deriv_arcsin]
theorem aZero : A 0 = 1 := by
  rw [A, dslope_same]
  exact sZero

theorem aFormula (n : ℕ) : C S n = ((n:ℝ)+1)*C A n := by
  rw [S, A, Cslope arcsinAn, Cder]

theorem sEq : deriv S =ᶠ[𝓝 (0:ℝ)] (fun x => x * S x + x * (x * deriv S x)) := by
  filter_upwards [Ioo_mem_nhds (show (-1:ℝ) < 0 by norm_num)
    (show (0:ℝ) < 1 by norm_num)] with x hx
  have hp : 0 < 1 - x^2 := by nlinarith [hx.1, hx.2]
  have h := ((((hasDerivAt_id' x).pow 2).const_sub 1).sqrt hp.ne').inv
    (sqrt_pos.mpr hp).ne'
  have e : S = fun u => (√(1-u^2))⁻¹ := by
    funext u
    simp [S, Real.deriv_arcsin]
  erw [e, h.deriv]
  have hs := Real.sq_sqrt hp.le
  have hs' := Real.sqrt_pos.mpr hp
  norm_num
  field_simp
  nlinarith [congrArg (fun z => x*z) hs]

theorem sStep (n : ℕ) : ((n:ℝ)+2)*C S (n+2) = ((n:ℝ)+1)*C S n := by
  have h := Ceq sEq (n+1)
  erw [Cder, Cadd (analyticAt_id.mul sAn) (analyticAt_id.mul (analyticAt_id.mul sAn.deriv)),
    Cx sAn, Cx (analyticAt_id.mul sAn.deriv)] at h
  cases n with
  | zero => norm_num at h ⊢; exact h
  | succ n =>
    erw [Cx sAn.deriv, Cder S n] at h
    push_cast at *
    linear_combination h

theorem aStep (n : ℕ) :
    ((n:ℝ)+2)*((n:ℝ)+3)*C A (n+2) = ((n:ℝ)+1)^2*C A n := by
  have h := sStep n
  rw [aFormula, aFormula] at h
  push_cast at h
  linear_combination h

theorem aOne : C A 1 = 0 := by
  have h := Ceq sEq 0
  rw [Cder, aFormula] at h
  norm_num at h
  linarith

