import QiSeventh
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! The unique inflection of the logarithm of every arctangent remainder. -/
open Real Set Filter MeasureTheory
open scoped Topology
noncomputable section
namespace QiArc
set_option maxHeartbeats 3800000

def H (n : ℕ) (x : ℝ) := (2*(n:ℝ)+1+1-2*b x)*U n x + U n x^2 - 2*b x

def coeff (n : ℕ) (x : ℝ) :=
  (2*(n:ℝ)+1+U n (max 1 x) - 2*b (max 1 x))/(max 1 x)

def E (n : ℕ) (x : ℝ) := exp (∫ t in (1:ℝ)..x, coeff n t)
def F (n : ℕ) (x : ℝ) := E n x * H n x

theorem Epos (n : ℕ) (x : ℝ) : 0 < E n x := exp_pos _

theorem continuous_A (n : ℕ) : Continuous (A n) :=
  continuous_iff_continuousAt.mpr fun x => ((mder n x).const_mul _).continuousAt

theorem continuous_U (n : ℕ) : Continuous (U n) :=
  ((continuous_const.add (continuous_id.pow 2)).mul (continuous_A n)).sub continuous_const

theorem continuous_b : Continuous b :=
  Continuous.div (by fun_prop) (by fun_prop) (fun _ => by positivity)

theorem ccoeff (n : ℕ) : Continuous (coeff n) := by
  have hu := continuous_U n
  have hb := continuous_b
  unfold coeff
  exact Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)

theorem eder (n : ℕ) (x : ℝ) :
    HasDerivAt (E n) (E n x * coeff n x) x := by
  have hc := ccoeff n
  exact (intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt).exp

theorem cF (n : ℕ) : Continuous (F n) := by
  have he : Continuous (E n) := continuous_iff_continuousAt.mpr fun x => (eder n x).continuousAt
  have hu := continuous_U n
  have hb := continuous_b
  unfold F H
  fun_prop

theorem bder {x : ℝ} (hx : 0 < x) :
    HasDerivAt b (2*b x*(1-b x)/x) x := by
  have h := (hasDerivAt_id' x).pow 2
  convert h.div (h.const_add 1) (show 1+x^2 ≠ 0 by positivity) using 1
  simp only [Pi.pow_apply]
  unfold b
  field_simp
  ring

theorem Fder (n : ℕ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (F n) (E n x*(1+U n x)*(U n x^2+2*b x*(2*b x-1))/x) x := by
  have hx' : 0 < x := by linarith
  have hb := (bder hx').const_mul 2
  have hu := uder n hx'
  have hh := (((hb.const_sub (2*(n:ℝ)+1+1)).mul hu).add (hu.pow 2)).sub hb
  convert (eder n x).mul hh using 1
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply, Pi.sub_apply]
  rw [coeff, max_eq_right hx.le]
  field_simp
  ring

theorem Fmono (n : ℕ) : StrictMonoOn (F n) (Ici 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (cF n).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  have hx' : 1 < x := hx
  have ht : 0 < x := by linarith
  have hb : 1/2 < b x := by
    unfold b
    rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hp : 0 < b x := by linarith
  have hq : 0 < 2*b x - 1 := by linarith
  have hu := unonneg n x
  have he := Epos n x
  rw [(Fder n hx').deriv]
  positivity

theorem relation (n : ℕ) {x : ℝ} (hx : 0 < x) :
    deriv (deriv (L n)) x = (2*(n:ℝ)+1)/(x^2*(1+U n x)^2*E n x) * F n x := by
  have he := Epos n x
  have hu := unonneg n x
  rw [lder2 n hx, F, H]
  field_simp
  ring

end QiArc

