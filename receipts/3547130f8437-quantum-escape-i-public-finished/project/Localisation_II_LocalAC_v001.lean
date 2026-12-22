import Localisation_II_FreeShift_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {f u v : ℝ → ℂ} {R : ℝ} {a b : ℂ}

def LocAC (u : ℝ → ℂ) := ∀ r : ℝ, 0 ≤ r → AbsolutelyContinuousOnInterval u 0 r

theorem ac_const (a : ℂ) (R : ℝ) :
    AbsolutelyContinuousOnInterval (fun _ => a) 0 R :=
  contDiff_const.contDiffOn.absolutelyContinuousOnInterval

theorem ac_integral (h : IntervalIntegrable f volume 0 R) :
    AbsolutelyContinuousOnInterval (fun x => ∫ t in (0:ℝ)..x, f t) 0 R := by
  have hh (L : ℂ →L[ℝ] ℝ) : IntervalIntegrable (fun t => L (f t)) volume 0 R :=
    intervalIntegrable_iff.mpr (L.integrable_comp h.def')
  have hr (L : ℂ →L[ℝ] ℝ) :
      AbsolutelyContinuousOnInterval (fun x => ((L (∫ t in (0:ℝ)..x, f t)):ℂ)) 0 R := by
    apply Complex.ofRealCLM.lipschitzWith.comp_absolutelyContinuousOnInterval
    apply ((hh L).absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc).congr
    intro x hx
    exact L.intervalIntegral_comp_comm (h.mono_set (uIcc_subset_uIcc left_mem_uIcc hx))
  apply ((hr Complex.reCLM).add ((hr Complex.imCLM).smul (ac_const Complex.I R))).congr
  intro x _
  exact Complex.re_add_im _

def expC (s x : ℝ) : ℂ := Real.exp (s*x)

def ode (s : ℝ) (a : ℂ) (f : ℝ → ℂ) (x : ℝ) :=
  expC s x * (a + ∫ t in (0:ℝ)..x, f t * expC (-s) t)

theorem ode_zero (s : ℝ) (a : ℂ) (f : ℝ → ℂ) : ode s a f 0 = a := by simp [ode,expC]

theorem ode_regular (hf : MemLp f 2 dx) (s : ℝ) (a : ℂ) :
    LocAC (ode s a f) ∧ ∀ᵐ x ∂dx,
      HasDerivAt (ode s a f) ((s:ℂ)*ode s a f x + f x) x := by
  have hi (r : ℝ) (hr : 0 ≤ r) :
      IntervalIntegrable (fun t => f t * expC (-s) t) volume 0 r := by
    have h : IntegrableOn f (Icc 0 r) :=
      (hf.mono_measure (local_le r)).integrable (by norm_num)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr).mpr
      (h.mul_continuousOn (by unfold expC; fun_prop) isCompact_Icc)
  constructor
  · intro r hr
    have e : ContDiff ℝ 1 (expC s) := Complex.ofRealCLM.contDiff.comp
      (show ContDiff ℝ 1 (fun x => Real.exp (s*x)) by fun_prop)
    exact e.contDiffOn.absolutelyContinuousOnInterval.smul
      ((ac_const a r).add (ac_integral (hi r hr)))
  have h1 := ae_all_iff.mpr fun n : ℕ => (hi n (Nat.cast_nonneg _)).ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae (s := Ici 0) h1,ae_restrict_mem measurableSet_Ici] with x hx hx0
  obtain ⟨n,hn⟩ := exists_nat_gt x
  have ht := hx n (by rw [uIcc_of_le (Nat.cast_nonneg _)]; exact ⟨hx0,hn.le⟩)
    0 left_mem_uIcc
  have he : HasDerivAt (expC s) (expC s x * (s:ℂ)) x := by
    have hh := (((hasDerivAt_id' x).const_mul s).exp).ofReal_comp
    rw [mul_one,Complex.ofReal_mul] at hh
    exact hh
  have hi' : expC s x * expC (-s) x = 1 := by
    unfold expC
    rw [← Complex.ofReal_mul,← Real.exp_add,neg_mul,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  have hh := he.mul (ht.const_add a)
  have hy : expC s x * (f x * expC (-s) x) = f x := by rw [mul_left_comm,hi',mul_one]
  rw [hy,mul_comm (expC s x) (s:ℂ),mul_assoc] at hh
  exact hh

end LocalisationII.Separation
