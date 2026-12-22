import Localisation_II_RealCut_v001
open MeasureTheory Filter Set Polynomial
open scoped Topology Real ENNReal ComplexConjugate
noncomputable section

open scoped InnerProductSpace LinearPMap
namespace LocalisationII.Separation
open Orbit

open Scatter
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  {A : H →L[ℂ] H} {V : ℝ → G →L[ℂ] G} {J : H →L[ℂ] G} {z a : H} {b : G} {C : ℝ}

/-! A bounded source operator and a possibly unbounded target generator.
Only strong continuity of the target group is required. -/

omit [CompleteSpace G] in
theorem group_norm (hv : Dynamics V) (t : ℝ) (x : G) : ‖V t x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ),hv.isom,← norm_eq_sqrt_re_inner]

omit [CompleteSpace G] in
theorem group_apply (hv : Dynamics V) {ι : Type*} {l : Filter ι} {f : ι → G}
    {s : ι → ℝ} {t : ℝ} {x : G} (hs : Tendsto s l (𝓝 t)) (hf : Tendsto f l (𝓝 x)) :
    Tendsto (fun i => V (s i) (f i)) l (𝓝 (V t x)) := by
  have h := (hv.cont x).continuousAt.tendsto.comp hs
  rw [tendsto_iff_dist_tendsto_zero] at hf h ⊢
  have ht := hf.add h
  rw [zero_add] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => dist_nonneg)
  intro i
  apply (dist_triangle _ (V (s i) x) _).trans
  apply add_le_add_left
  rw [dist_eq_norm,← map_sub,group_norm hv,dist_eq_norm]

def Defect (A : H →L[ℂ] H) (V : ℝ → G →L[ℂ] G) (J : H →L[ℂ] G) (a : H) (b : G) : Prop :=
  ∀ x, HasDerivAt (fun t => V t (J x))
    ((-Complex.I) • (J (A x) - ⟪a,x⟫_ℂ • b)) 0

def path (A : H →L[ℂ] H) (V : ℝ → G →L[ℂ] G) (J : H →L[ℂ] G) (z : H) (t : ℝ) :=
  V (-t) (J (U A t z))

def rateVec (A : H →L[ℂ] H) (V : ℝ → G →L[ℂ] G) (a : H) (b : G) (z : H) (t : ℝ) :=
  (-Complex.I * ⟪a,U A t z⟫_ℂ) • V (-t) b

omit [CompleteSpace G] in
theorem path_deriv (hv : Dynamics V) (hj : Defect A V J a b) (z : H) (t : ℝ) :
    HasDerivAt (path A V J z) (rateVec A V a b z t) t := by
  have h1 : HasDerivAt (fun s => J (U A s z)) (J ((-Complex.I) • A (U A t z))) t :=
    (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t (U_vec A z t)
  have h2 := hj (U A t z)
  rw [hasDerivAt_iff_tendsto_slope_zero] at h1 h2 ⊢
  have ht : Tendsto (fun h : ℝ => -(t+h)) (𝓝[≠] 0) (𝓝 (-t)) := by
    have hh := ((continuous_const.add continuous_id').neg :
      Continuous (fun r : ℝ => -(t+r))).continuousAt (x := 0)
    have he : Tendsto (fun h : ℝ => -(t+h)) (𝓝[≠] 0) (𝓝 (-(t+0))) := hh.tendsto.mono_left nhdsWithin_le_nhds
    rw [add_zero] at he
    exact he
  have h := group_apply hv ht (h1.sub h2)
  rw [map_smul,smul_sub,sub_sub_cancel,smul_smul,map_smul] at h
  apply h.congr'
  filter_upwards with r
  simp only [path,zero_add,hv.start,← smul_sub,sub_sub_sub_cancel_right,
    ContinuousLinearMap.map_smul_of_tower,map_sub,← hv.add,show -(t+r)+r = -t by ring]

end LocalisationII.Separation
