import Localisation_II_TraceSolver_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

variable {W : ℝ → ℝ} {M : ℝ} {z y : Space} {a b : ℂ}

theorem slope_zero {u v : ℝ → ℂ} (hu : LocAC u) (hz : u =ᵐ[dx] (fun _ => 0))
    (hd : ∀ᵐ x ∂dx, HasDerivAt u (v x) x) : v =ᵐ[dx] (fun _ => 0) := by
  have hh := Measure.eqOn_of_ae_eq hz hu.cont continuousOn_const
    (by rw [interior_Ici,closure_Ioi])
  filter_upwards [hd,ae_restrict_mem measurableSet_Ici,ae_restrict_of_ae (s := Ici 0) para]
    with x hx hx0 hn
  have he : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hn)
  apply hx.unique
  apply (hasDerivAt_const x (0:ℂ)).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds he] with t ht
  exact hh (le_of_lt ht)

theorem zero_profile (h : Profile W 0 y a b) : y = 0 := by
  obtain ⟨u,v,hu,_,_,_,h1,h2,h3,h4⟩ := h
  have hz : u =ᵐ[dx] (fun _ => 0) := hu.trans (Lp.coeFn_zero ℂ 2 dx)
  have hv := slope_zero h1 hz h3
  have he := slope_zero h2 hv (v := fun x => (W x:ℂ)*u x - y x) h4
  apply Lp.ext
  filter_upwards [hz,he,Lp.coeFn_zero ℂ 2 dx] with x hx ht h0
  rw [hx,mul_zero,zero_sub,neg_eq_zero] at ht
  rw [h0,Pi.zero_apply,ht]

/-- Solve the free equation -u'' + u = f with a prescribed value a
at zero. The potential enters the output only as bounded multiplication. -/
theorem shift_profile (h : Potential W M) (f : Space) (a : ℂ) :
    ∃ u, Profile W u (f - u + potential h u) a (traceInput f - a) := by
  obtain ⟨w,hw,hw2,hw0,hd⟩ := first_backward (Lp.memLp f)
  obtain ⟨u,hu,hu2,hu0,he⟩ := first_forward hw2 a
  let z := hu2.toLp u
  have hz : u =ᵐ[dx] z := hu2.coeFn_toLp.symm
  refine ⟨z,u,w-u,hz,hu0,?_,hw2.sub hu2,hu,fun r hr => (hw r hr).sub (hu r hr),he,?_⟩
  · rw [Pi.sub_apply,hw0,hu0]
  filter_upwards [hd,he,hz,potential_ae h z,Lp.coeFn_sub f z,
    Lp.coeFn_add (f-z) (potential h z)] with x hd' he' h1 h2 h3 h4
  rw [h4,Pi.add_apply,h3,Pi.sub_apply,h2,← h1]
  rw [show (W x:ℂ)*u x - (f x-u x+(W x:ℂ)*u x) =
    (w x-f x) - (w x-u x) by ring]
  exact hd'.sub he'

end LocalisationII.Separation
